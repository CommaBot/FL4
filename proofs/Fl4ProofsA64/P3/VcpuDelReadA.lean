/-
P3 (aarch64, A64-P3 S4): **`vcpu.read_state_to_frame` refinement on `JStage3TA`**.

Lifts `vcpu.read_state_to_frame` ↔ `fl4ReadStateToFrame` across all 6 mask bits
(`EL1_SYSREGS`, `HYP`, `TIMER`, `VGIC`, `VGIC_LR`, `GPRS`) onto `JStage3TA` +
`SchedValidA` + `VcpuRec6A` + `Clock`, using `JStage3TA.of_vcpuStepA` once at the end.

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuDelFrameA
import Fl4ProofsA64.P3.VcpuFrameMemA
import Fl4ProofsA64.P3.FrAgDefA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST
open Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section read_stage3
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem lift_ok {α : Type} (x : α) : lift x = ok x := rfl

private theorem u64_mul_okR {x y : U64} (h : x.val * y.val < 2 ^ 64) :
    x * y = ok ⟨BitVec.ofNat 64 (x.val * y.val)⟩ := by
  have h1 : UScalar.check_bounds UScalarTy.U64 (x.val * y.val) = true := by
    simp only [UScalar.check_bounds, UScalar.cMax, UScalarTy.numBits, decide_eq_true_eq]
    omega
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption
  rw [dif_pos h1]
  dsimp only; congr 1; apply UScalar.eq_of_val_eq
  show (UScalar.ofNatCore (x.val * y.val) _).val = (BitVec.ofNat 64 (x.val * y.val)).toNat
  rw [UScalar.ofNatCore_val_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem inUserFrame_of_kheapR {p : ObjRef} {σ σ' : State Unit}
    (hkh : σ'.kheap = σ.kheap) (h : inUserFrame p σ) : inUserFrame p σ' := by
  simpa [inUserFrame, hkh] using h

private theorem u64_ofNat_valR (r : U64) : (⟨BitVec.ofNat 64 r.val⟩ : U64) = r :=
  UScalar.eq_of_val_eq (by
    change (BitVec.ofNat 64 r.val).toNat = r.val
    rw [BitVec.toNat_ofNat]
    have := r.hBounds; simp only [UScalar.size, UScalarTy.numBits] at this
    exact Nat.mod_eq_of_lt this)

private theorem vcpu_reg_get_u64_eqR (s : S) (vc r : U64) (hr : r.val < 64) :
    vcpu.reg_get st s vc r = ok (L.mem s (vcpuRegWA vc r.val)) := by
  have h := vcpu_reg_get_eqA (L := L) s vc hr
  rwa [u64_ofNat_valR] at h

private theorem storeWordOffs_eqR (frame : ObjRef) (k : Nat) (w : Word) (σ : State Unit)
    (hal : bufAddr frame k &&& mask 3 = 0) (huf : inUserFrame (bufAddr frame k) σ) :
    storeWordOffs (Z := Unit) frame k w σ =
      ({((), setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr frame k) w))}, False) := by
  unfold storeWordOffs
  rw [nd_bind_oneSc (m := NonDet.get) rfl]
  have ha1 : NonDet.assert (inUserFrame (bufAddr frame k) σ) σ = ({((), σ)}, False) := by
    unfold NonDet.assert; exact Prod.ext (by ext x; simp [huf]) (by simp [huf])
  rw [show frame + BitVec.ofNat 64 (k * wordSize) = bufAddr frame k from rfl, nd_bind_oneSc ha1]
  have hsw : storeWord (bufAddr frame k) w σ.machineState =
      ({((), { σ.machineState with underlyingMemory := storeMem σ.machineState.underlyingMemory (bufAddr frame k) w })}, False) := by
    unfold storeWord
    have ha2 : NonDet.assert (bufAddr frame k &&& mask 3 = 0) σ.machineState = ({((), σ.machineState)}, False) := by
      unfold NonDet.assert; exact Prod.ext (by ext x; simp [hal]) (by simp [hal])
    rw [nd_bind_oneSc ha2]; rfl
  unfold doMachineOp
  rw [nd_bind_oneSc (m := NonDet.gets _) rfl]
  have hsf : NonDet.selectF (storeWord (bufAddr frame k) w σ.machineState) σ =
      ({(((), { σ.machineState with underlyingMemory := storeMem σ.machineState.underlyingMemory (bufAddr frame k) w }), σ)}, False) := by
    rw [hsw]; simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    exact ⟨Set.ext fun x => by simp [Prod.ext_iff], trivial⟩
  rw [nd_bind_oneSc hsf]; dsimp only
  rw [nd_bind_oneSc (m := NonDet.modify _) rfl]; rfl

private theorem mapMx_appendR {α : Type} (f : α → SMonad Unit Unit) (xs ys : List α) (σ : State Unit) :
    NonDet.mapMx f (xs ++ ys) σ = (NonDet.mapMx f xs >>= fun _ => NonDet.mapMx f ys) σ := by
  induction xs generalizing σ with
  | nil =>
    change NonDet.mapMx f ys σ = (NonDet.pure () >>= fun _ => NonDet.mapMx f ys) σ
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl]
  | cons a tl ih =>
    change (f a >>= fun _ => NonDet.mapMx f (tl ++ ys)) σ =
           ((f a >>= fun _ => NonDet.mapMx f tl) >>= fun _ => NonDet.mapMx f ys) σ
    rw [nd_bind_assocSc]
    have hfn : (fun _ : Unit => NonDet.mapMx f (tl ++ ys)) =
        (fun _ : Unit => NonDet.mapMx f tl >>= fun _ => NonDet.mapMx f ys) := by
      funext _; funext σ1; exact ih σ1
    rw [hfn]

private theorem sm_el1_okR : fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS = ok 1#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS.spec
private theorem sm_hyp_okR : fl4_abi.consts.vcpu_state_mask.HYP = ok 2#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.HYP.spec
private theorem sm_timer_okR : fl4_abi.consts.vcpu_state_mask.TIMER = ok 4#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.TIMER.spec
private theorem sm_vgic_okR : fl4_abi.consts.vcpu_state_mask.VGIC = ok 8#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC.spec
private theorem sm_gprs_okR : fl4_abi.consts.vcpu_state_mask.GPRS = ok 16#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.GPRS.spec
private theorem sm_vgic_lr_okR : fl4_abi.consts.vcpu_state_mask.VGIC_LR = ok 32#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC_LR.spec

private theorem fl4UserRegs_getElemR (i : Nat) (hi : i < 37) :
    fl4UserRegs[i]'(by simp [fl4UserRegs]; omega) = idxRegA i := by
  have : i < 37 := hi; interval_cases i <;> rfl

private theorem regIdxA_idxRegR (i : Nat) (hi : i < 37) :
    regIdxA (idxRegA i) = ⟨BitVec.ofNat 64 i⟩ := by
  interval_cases i <;> rfl

/-- The 128-word write footprint of `vcpu.read_state_to_frame` at `frame`. -/
def FrameWinW (frame : U64) (b : U64) : Prop :=
  ∃ k < 128, b = wa frame ⟨BitVec.ofNat 64 (8 * k)⟩

/-- Compact loop invariant maintained across every single word store inside
`vcpu.read_state_to_frame`, discharged into `JStage3TA.of_vcpuStepA` once at the end. -/
private structure ReadInvA (s0 : S) (σ0 : Fl4SpecA64.State Unit) (frame : U64)
    (Bf : Set (U64 × Fl4SpecA64.Word)) (s1 : S) (σ1 : Fl4SpecA64.State Unit) : Prop where
  wr : WritesIn st s0 s1 (FrameWinW frame)
  eqUm : σ1 = setUm σ0 σ1.machineState.underlyingMemory
  umOff : ∀ p : ObjRef,
    (∀ k < 128, ¬ (frame.val + 8 * k ≤ (fl4Ptr p).val ∧ (fl4Ptr p).val < frame.val + 8 * k + 8)) →
    σ1.machineState.underlyingMemory p = σ0.machineState.underlyingMemory p
  buf : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 →
    (L.mem s1 (bufW bp.1 j)).bv = loadWordAt σ1.machineState.underlyingMemory (bufAddr bp.2 j.val) ∧
    (bufAddr bp.2 j.val).toNat % 8 = 0
  ag : ∀ c : U64, Aligned c → (L.mem s0 c).bv = loadWordAt σ0.machineState.underlyingMemory (specPtr c) →
    (L.mem s1 c).bv = loadWordAt σ1.machineState.underlyingMemory (specPtr c)

private theorem ReadInvA.refl {s0 : S} {σ0 : Fl4SpecA64.State Unit} {frame : U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    (hBuf : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 →
      (L.mem s0 (bufW bp.1 j)).bv = loadWordAt σ0.machineState.underlyingMemory (bufAddr bp.2 j.val) ∧
      (bufAddr bp.2 j.val).toNat % 8 = 0) :
    ReadInvA (L := L) s0 σ0 frame Bf s0 σ0 :=
  ⟨⟨rfl, rfl, fun _ _ _ => rfl⟩, rfl, fun _ _ => rfl, hBuf, fun _ _ h => h⟩

private theorem ReadInvA.kheap {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit} {frame : U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)} (I : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1) :
    σ1.kheap = σ0.kheap := by
  rw [I.eqUm]; rfl

private theorem frame_word_valA {frame : U64} (hfit : frame.val + 1024 ≤ 2 ^ 64) {k : Nat} (hk : k < 128) :
    (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val = frame.val + 8 * k := by
  have hk8 : (⟨BitVec.ofNat 64 (8 * k)⟩ : U64).val = 8 * k := by
    show (BitVec.ofNat 64 (8 * k)).toNat = 8 * k
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [wa_valm, hk8]; exact Nat.mod_eq_of_lt (by omega)

private theorem frame_word_alA {frame : U64} (hfit : frame.val + 1024 ≤ 2 ^ 64)
    (hal : frame.val % 8 = 0) {k : Nat} (hk : k < 128) :
    Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) := by
  show (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val % 8 = 0
  rw [frame_word_valA hfit hk]; omega

private theorem frame_bufAddr_al3A {frame : U64} (hfit : frame.val + 1024 ≤ 2 ^ 64)
    (hal : frame.val % 8 = 0) {k : Nat} (hk : k < 128) :
    bufAddr (specPtr frame) k &&& Fl4SpecA64.mask 3 = 0 := by
  have hsp : specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) = bufAddr (specPtr frame) k :=
    specPtr_wa_wordA (by omega)
  rw [← hsp]
  have hba : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).val % 8 = 0 := frame_word_alA hfit hal hk
  have hsp8 : (specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).toNat % 8 = 0 := by
    unfold specPtr; rw [BitVec.toNat_add]
    have hsh8 : pptrShiftA.toNat % 8 = 0 := by decide
    have hb8 : (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩).bv.toNat % 8 = 0 := hba
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h7 : (Fl4SpecA64.mask 3 : Word).toNat = 7 := by decide
  rw [h7]
  have hm := Nat.and_two_pow_sub_one_eq_mod (specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).toNat 3
  simpa using hm.trans hsp8

private theorem storeMem_byte_neA (um : Word → Word8) (b : U64) (p : ObjRef) (w : Word)
    (hfit : b.val + 8 ≤ 2 ^ 64)
    (hout : ¬ (b.val ≤ (fl4Ptr p).val ∧ (fl4Ptr p).val < b.val + 8)) :
    storeMem um (specPtr b) w p = um p := by
  have hne : ∀ i : Nat, i < 8 → p ≠ specPtr b + BitVec.ofInt 64 (Int.ofNat i) := fun i hi e => by
    have hof : BitVec.ofInt 64 (Int.ofNat i) = BitVec.ofNat 64 i := by simp [BitVec.ofInt_natCast]
    rw [hof] at e
    have hfp : fl4Ptr p = ⟨b.bv + BitVec.ofNat 64 i⟩ := by
      rw [e]; unfold fl4Ptr specPtr; congr 1
      rw [BitVec.add_assoc, BitVec.add_comm pptrShiftA, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have hv : (fl4Ptr p).val = b.val + i := by
      rw [hfp]; change (b.bv + BitVec.ofNat 64 i).toNat = b.val + i
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hbv : b.bv.toNat = b.val := rfl
      have hlt : i < 2 ^ 64 := by omega
      rw [hbv, Nat.mod_eq_of_lt hlt]; exact Nat.mod_eq_of_lt (by omega)
    exact hout ⟨by omega, by omega⟩
  have hne' : ∀ k : Int, 0 ≤ k → k < 8 → p ≠ specPtr b + BitVec.ofInt 64 k := fun k hk0 hk8 => by
    have hk : k = Int.ofNat k.toNat := (Int.toNat_of_nonneg hk0).symm
    rw [hk]; exact hne k.toNat (by omega)
  unfold storeMem
  rw [intUpto_07]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [Function.update_of_ne (hne' 7 (by omega) (by omega)),
      Function.update_of_ne (hne' 6 (by omega) (by omega)),
      Function.update_of_ne (hne' 5 (by omega) (by omega)),
      Function.update_of_ne (hne' 4 (by omega) (by omega)),
      Function.update_of_ne (hne' 3 (by omega) (by omega)),
      Function.update_of_ne (hne' 2 (by omega) (by omega)),
      Function.update_of_ne (hne' 1 (by omega) (by omega)),
      Function.update_of_ne (hne' 0 (by omega) (by omega))]

private theorem ReadInvA.step {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit} {frame : U64}
    {Bf : Set (U64 × Fl4SpecA64.Word)}
    (I : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1)
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hal : frame.val % 8 = 0)
    (hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j))
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ0)
    {k : Nat} (hk : k < 128) (w : U64) :
    let b := wa frame ⟨BitVec.ofNat 64 (8 * k)⟩
    let σ2 := setUm σ1 (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv)
    storeWordOffs (Z := Unit) (specPtr frame) k w.bv σ1 = ({((), σ2)}, False) ∧
    ReadInvA (L := L) s0 σ0 frame Bf (L.wr s1 b w) σ2 := by
  dsimp only
  set b : U64 := wa frame ⟨BitVec.ofNat 64 (8 * k)⟩
  set σ2 := setUm σ1 (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv)
  have hba : Aligned b := frame_word_alA hfit hal hk
  have hsp : specPtr b = bufAddr (specPtr frame) k := specPtr_wa_wordA (by omega)
  have hal3 : bufAddr (specPtr frame) k &&& mask 3 = 0 := frame_bufAddr_al3A hfit hal hk
  have huf1 : inUserFrame (bufAddr (specPtr frame) k) σ1 := inUserFrame_of_kheapR I.kheap (huf k hk)
  refine ⟨storeWordOffs_eqR (specPtr frame) k w.bv σ1 hal3 huf1, ?_⟩
  have ag : ∀ c : U64, Aligned c → (L.mem s0 c).bv = loadWordAt σ0.machineState.underlyingMemory (specPtr c) →
      (L.mem (L.wr s1 b w) c).bv =
        loadWordAt (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv) (specPtr c) := by
    intro c cal h0
    by_cases heq : c = b
    · rw [heq, L.mem_wr_same hba, hsp, load_store_same]
    · rw [L.mem_wr_ne hba cal (fun e => heq (UScalar.eq_of_val_eq e).symm)]
      have al8 : ∀ x : U64, Aligned x → (specPtr x).toNat % 8 = 0 := fun x hx => by
        unfold specPtr; rw [BitVec.toNat_add]
        have hsh8 : pptrShiftA.toNat % 8 = 0 := by decide
        have hb8 : x.bv.toNat % 8 = 0 := hx
        omega
      rw [load_store_other _ _ (hsp ▸ al8 b hba) (al8 c cal) (fun e => heq (specPtr_inj (e.trans hsp.symm)))]
      exact I.ag c cal h0
  refine ⟨(I.wr.trans (writesIn_wr hba)).mono fun _ h => h.elim id fun e => e ▸ ⟨k, hk, rfl⟩, ?_, ?_, ?_, ag⟩
  · dsimp only [σ2]; rw [I.eqUm]; rfl
  · intro p hp
    change storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv p = _
    rw [← hsp, storeMem_byte_neA _ b p _ (by rw [frame_word_valA hfit hk]; omega)
      (by rw [frame_word_valA hfit hk]; exact hp k hk)]
    exact I.umOff p hp
  · intro bp hbp j hj
    have hbwAl : Aligned (bufW bp.1 j) := hBfAl bp hbp j hj
    have hbwSp : specPtr (bufW bp.1 j) = bufAddr bp.2 j.val := by
      rw [hBfSpec bp hbp]; unfold bufW specPtr bufAddr wordSize
      have hmul : (core.num.U64.wrapping_mul j 8#u64).bv = BitVec.ofNat 64 (j.val * 8) := by
        apply BitVec.eq_of_toNat_eq
        have h8 : (8#u64 : U64).val = 8 := rfl
        have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        change (core.num.U64.wrapping_mul j 8#u64).val = _
        rw [core.num.U64.wrapping_mul_val_eq, h8, hs, BitVec.toNat_ofNat]
      have hwa : (wa bp.1 (core.num.U64.wrapping_mul j 8#u64)).bv = bp.1.bv + (core.num.U64.wrapping_mul j 8#u64).bv := rfl
      rw [hwa, hmul, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (j.val * 8)) pptrShiftA, ← BitVec.add_assoc]
    refine ⟨?_, (I.buf bp hbp j hj).2⟩
    change (L.mem (L.wr s1 b w) (bufW bp.1 j)).bv =
      loadWordAt (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) k) w.bv) (bufAddr bp.2 j.val)
    by_cases heq : bufW bp.1 j = b
    · rw [heq, L.mem_wr_same hba, ← hbwSp, heq, hsp, load_store_same]
    · rw [L.mem_wr_ne hba hbwAl (fun e => heq (UScalar.eq_of_val_eq e).symm)]
      have hne_sp : bufAddr bp.2 j.val ≠ bufAddr (specPtr frame) k := fun e =>
        heq (specPtr_inj (hbwSp.trans (e.trans hsp.symm)))
      have ha1 : (bufAddr (specPtr frame) k).toNat % 8 = 0 := by
        rw [← hsp]; unfold specPtr; rw [BitVec.toNat_add]
        have hsh8 : pptrShiftA.toNat % 8 = 0 := by decide
        have hb8 : b.bv.toNat % 8 = 0 := hba
        omega
      have ha2 : (bufAddr bp.2 j.val).toNat % 8 = 0 := (I.buf bp hbp j hj).2
      rw [load_store_other _ _ ha1 ha2 hne_sp]
      exact (I.buf bp hbp j hj).1

/-- Helper: `copyRegsToFrame` cons reduction (without `VcpuXferStateA`). -/
private theorem copyRegsToFrame_consR (vc frame : ObjRef) (r : Nat) (rs : List Nat)
    {σ : State Unit} {v : Vcpu} (hk : σ.kheap vc = some (.archObj (.vcpu v)))
    (hal : bufAddr frame r &&& mask 3 = 0) (huf : inUserFrame (bufAddr frame r) σ) :
    copyRegsToFrame vc frame (r :: rs) σ =
      copyRegsToFrame vc frame rs
        (setUm σ (storeMem σ.machineState.underlyingMemory (bufAddr frame r) (fl4VcpuRegGet v r))) := by
  unfold copyRegsToFrame
  change ((do let w ← fl4VcpuGet vc r; storeWordOffs frame r w) >>= fun _ => NonDet.mapMx _ rs) σ = _
  rw [nd_bind_oneSc (by
    rw [nd_bind_oneSc (fl4VcpuGet_eqA r hk), storeWordOffs_eqR frame r (fl4VcpuRegGet v r) σ hal huf])]

/-- Helper: `asUser t (getRegister r)` on a TCB `x`. -/
private theorem asUser_getReg_eqR {σ : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x)) (r : Register) :
    asUser t (getRegister r) σ = ({(x.tcbArch.tcbContext.userRegs r, σ)}, False) := by
  have hg : NonDet.getsThe (getTcb (Z := Unit) t) σ = ({(x, σ)}, False) := by
    simp [NonDet.getsThe, getTcb, readObject, hk, NonDet.assertOpt]; rfl
  have ho : getObject (Z := Unit) t σ = ({(.tcb x, σ)}, False) := by
    simp [getObject, NonDet.getsThe, readObject, hk, NonDet.assertOpt]; rfl
  have hsel : NonDet.selectF (getRegister r (archTcbContextGet x.tcbArch)) σ =
      ({((x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext), σ)}, False) := by
    have h1 : getRegister r (archTcbContextGet x.tcbArch) =
        ({(x.tcbArch.tcbContext.userRegs r, x.tcbArch.tcbContext)}, False) := rfl
    rw [h1]
    simp only [NonDet.selectF, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨Set.ext fun y => ?_, trivial⟩
    simp [Prod.ext_iff]
  have hso : setObject (Z := Unit) t (.tcb { x with tcbArch := archTcbContextSet x.tcbArch.tcbContext x.tcbArch }) σ =
      ({((), σ)}, False) := by
    unfold setObject
    rw [nd_bind_singleA ho, nd_bind_singleA (show (NonDet.assert (aType (.tcb x) = aType (.tcb _)) :
        NonDet (State Unit) Unit) σ = ({((), σ)}, False) by simp [NonDet.assert, aType]),
      nd_bind_singleA (show NonDet.get σ = ({(σ, σ)}, False) from rfl)]
    have hupd : { σ with kheap := Function.update σ.kheap t (some (.tcb x)) } = σ := by
      have hfe : Function.update σ.kheap t (some (.tcb x)) = σ.kheap := Function.update_eq_self_iff.2 hk.symm
      rw [hfe]
    exact congrArg (fun s => ({((), s)}, False)) hupd
  unfold asUser
  rw [nd_bind_oneA hg, nd_bind_oneA (show (pure (archTcbContextGet x.tcbArch) : SMonad Unit UserContext) σ = _ from rfl),
    nd_bind_oneA hsel]
  dsimp only
  rw [nd_bind_oneA (show (pure _ : SMonad Unit Tcb) σ = _ from rfl), nd_bind_oneA hso]
  rfl

/-- Helper: `vcpu.copy_reg_range_to_frame` refines `copyRegsToFrame` under `ReadInvA`. -/
private theorem copy_reg_range_invA {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc frame start end_incl : U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {xv : Fl4SpecA64.Vcpu}
    (I1 : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1)
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hal : frame.val % 8 = 0)
    (hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j))
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ0)
    (hkv : σ0.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    (hSnap : ∀ i < 64, (L.mem s0 (vcpuRegWA vc i)).bv = fl4VcpuRegGet xv i)
    (hVcOff : ∀ i < 64, Aligned (vcpuRegWA vc i) ∧ ¬ FrameWinW frame (vcpuRegWA vc i))
    (hle : start.val ≤ end_incl.val) (hend : end_incl.val < 64) :
    vcpu.copy_reg_range_to_frame st s1 vc frame start end_incl ⦃ s2 =>
      ∃ σ2, copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ1 = ({((), σ2)}, False) ∧
        ReadInvA (L := L) s0 σ0 frame Bf s2 σ2 ⦄ := by
  unfold vcpu.copy_reg_range_to_frame vcpu.copy_reg_range_to_frame_loop
  let Post : S → Prop := fun s2 =>
    ∃ σ2, copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange start.val end_incl.val) σ1 = ({((), σ2)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf s2 σ2
  let Inv : S × U64 → Prop := fun p =>
    start.val ≤ p.2.val ∧ p.2.val ≤ end_incl.val + 1 ∧
    ∃ σk, copyRegsToFrame (specPtr vc) (specPtr frame) (List.range' start.val (p.2.val - start.val)) σ1 = ({((), σk)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf p.1 σk
  have hInv0 : Inv (s1, start) :=
    ⟨le_rfl, by dsimp only; omega, σ1, by dsimp only; simp [copyRegsToFrame, NonDet.mapMx]; rfl, I1⟩
  apply loop.spec_decr_nat (measure := fun p => end_incl.val + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact hInv0
  rintro ⟨sk, r⟩ ⟨hlo, hhi, σk, hspec_k, Ik⟩
  dsimp only at hlo hhi ⊢
  unfold vcpu.copy_reg_range_to_frame_loop.body
  by_cases hle_r : r ≤ end_incl
  · have hr_le : r.val ≤ end_incl.val := hle_r
    have hr64 : r.val < 64 := by omega
    rw [if_pos hle_r, u64_mul_okR (by change r.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok,
        vcpu_reg_get_u64_eqR sk vc r hr64, bind_ok, L.write_eq, bind_ok,
        u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    have hmul : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
    rw [hmul]
    have hreg_eq : L.mem sk (vcpuRegWA vc r.val) = L.mem s0 (vcpuRegWA vc r.val) :=
      Ik.wr.mem_eq (hVcOff r.val hr64).1 (hVcOff r.val hr64).2
    obtain ⟨hst, Ik'⟩ := Ik.step hfit hal hBfAl hBfSpec huf (k := r.val) (by omega) (L.mem sk (vcpuRegWA vc r.val))
    have hkv_k : σk.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [Ik.kheap]; exact hkv
    have hstep_spec : copyRegsToFrame (specPtr vc) (specPtr frame) (List.range' start.val (r.val + 1 - start.val)) σ1 =
        ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) r.val)
          (L.mem sk (vcpuRegWA vc r.val)).bv))}, False) := by
      have hlen : r.val + 1 - start.val = (r.val - start.val) + 1 := by omega
      rw [hlen, List.range'_concat]
      have hadd : start.val + (r.val - start.val) = r.val := by omega
      rw [Nat.one_mul, hadd]
      unfold copyRegsToFrame at hspec_k ⊢
      rw [mapMx_appendR, nd_bind_oneSc hspec_k]
      change copyRegsToFrame (specPtr vc) (specPtr frame) [r.val] σk = _
      rw [copyRegsToFrame_consR _ _ r.val [] hkv_k (frame_bufAddr_al3A hfit hal (by omega))
            (inUserFrame_of_kheapR Ik.kheap (huf r.val (by omega))),
          ← hSnap r.val hr64, ← hreg_eq]
      simp [copyRegsToFrame, NonDet.mapMx]; rfl
    have hr1 : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = r.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hr1]; omega, by rw [hr1]; omega, _, by rw [hr1]; exact hstep_spec, Ik'⟩, by dsimp only; rw [hr1]; omega⟩
  · rw [if_neg hle_r, WP.spec_ok]
    have hreq : r.val = end_incl.val + 1 := by have : ¬ r.val ≤ end_incl.val := hle_r; omega
    refine ⟨σk, ?_, Ik⟩
    unfold idxRange; rw [← hreq]; exact hspec_k

/-- Helper: `vcpu.read_state_to_frame_loop0` (VGIC AP1R0..3). -/
private theorem read_ap1r_loop_invA {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc frame : U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {xv : Fl4SpecA64.Vcpu}
    (I1 : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1)
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hal : frame.val % 8 = 0)
    (hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j))
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ0)
    (hkv : σ0.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    (hSnap : ∀ i < 64, (L.mem s0 (vcpuRegWA vc i)).bv = fl4VcpuRegGet xv i)
    (hVcOff : ∀ i < 64, Aligned (vcpuRegWA vc i) ∧ ¬ FrameWinW frame (vcpuRegWA vc i)) :
    vcpu.read_state_to_frame_loop0 st s1 vc frame fl4GicV3 fl4_abi.consts.vcpu_reg.VGIC_AP1R0 ⦃ s2 =>
      ∃ σ2, (NonDet.mapMx (fun r => do
          let w ← if fl4GicV3 then fl4VcpuGet (specPtr vc) r else pure 0
          storeWordOffs (specPtr frame) r w) (idxRange vrVgicAp1r0 vrVgicAp1r3)) σ1 = ({((), σ2)}, False) ∧
        ReadInvA (L := L) s0 σ0 frame Bf s2 σ2 ⦄ := by
  unfold vcpu.read_state_to_frame_loop0
  have h44 : fl4_abi.consts.vcpu_reg.VGIC_AP1R0.val = vrVgicAp1r0 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R0 vrVgicAp1r0; rfl
  have h47 : fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val = vrVgicAp1r3 := by
    unfold fl4_abi.consts.vcpu_reg.VGIC_AP1R3 vrVgicAp1r3; rfl
  let stepSpec : Nat → SMonad Unit Unit := fun r => do
    let w ← if fl4GicV3 then fl4VcpuGet (specPtr vc) r else pure 0
    storeWordOffs (specPtr frame) r w
  let Inv : S × U64 → Prop := fun p =>
    vrVgicAp1r0 ≤ p.2.val ∧ p.2.val ≤ vrVgicAp1r3 + 1 ∧
    ∃ σk, NonDet.mapMx stepSpec (List.range' vrVgicAp1r0 (p.2.val - vrVgicAp1r0)) σ1 = ({((), σk)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf p.1 σk
  let Post : S → Prop := fun s2 =>
    ∃ σ2, (NonDet.mapMx stepSpec (idxRange vrVgicAp1r0 vrVgicAp1r3)) σ1 = ({((), σ2)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf s2 σ2
  apply loop.spec_decr_nat (measure := fun p => vrVgicAp1r3 + 1 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by rw [h44], by rw [h44]; unfold vrVgicAp1r0 vrVgicAp1r3; decide,
     σ1, by rw [h44]; simp [NonDet.mapMx]; rfl, I1⟩
  rintro ⟨sk, r⟩ ⟨hsr, hre, σk, hspec_k, Ik⟩
  dsimp only at hsr hre ⊢; unfold vcpu.read_state_to_frame_loop0.body
  by_cases hle_r : r ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3
  · have hle_rv : r.val ≤ vrVgicAp1r3 := by
      have : r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle_r; omega
    have hr64 : r.val < 64 := by unfold vrVgicAp1r3 at *; omega
    have hval_ok : (if fl4GicV3 = true then vcpu.reg_get st sk vc r else ok 0#u64) =
        ok (if fl4GicV3 then L.mem sk (vcpuRegWA vc r.val) else 0#u64) := by
      cases fl4GicV3
      · simp
      · simp [vcpu_reg_get_u64_eqR sk vc r hr64]
    rw [if_pos hle_r, hval_ok, bind_ok,
        u64_mul_okR (by change r.val * 8 < 2 ^ 64; omega), bind_ok,
        lift_ok, bind_ok, L.write_eq, bind_ok, u64_add_ok (by change r.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if fl4GicV3 then L.mem sk (vcpuRegWA vc r.val) else 0#u64
    have hmul : (⟨BitVec.ofNat 64 (r.val * 8#u64.val)⟩ : U64) = ⟨BitVec.ofNat 64 (8 * r.val)⟩ := by
      congr 1; congr 1; change r.val * 8 = 8 * r.val; omega
    rw [hmul]
    obtain ⟨hst, Ik'⟩ := Ik.step hfit hal hBfAl hBfSpec huf (k := r.val) (by omega) w
    have hkv_k : σk.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [Ik.kheap]; exact hkv
    have hw_bv : w.bv = if fl4GicV3 then fl4VcpuRegGet xv r.val else 0 := by
      dsimp only [w]
      cases fl4GicV3
      · rfl
      · simp only [↓reduceIte]
        rw [Ik.wr.mem_eq (hVcOff r.val hr64).1 (hVcOff r.val hr64).2]
        exact hSnap r.val hr64
    have hstep_spec : NonDet.mapMx stepSpec (List.range' vrVgicAp1r0 (r.val + 1 - vrVgicAp1r0)) σ1 =
        ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) r.val) w.bv))}, False) := by
      have hlen : r.val + 1 - vrVgicAp1r0 = (r.val - vrVgicAp1r0) + 1 := by omega
      rw [hlen, List.range'_concat]
      have hadd : vrVgicAp1r0 + (r.val - vrVgicAp1r0) = r.val := by omega
      rw [Nat.one_mul, hadd, mapMx_appendR, nd_bind_oneSc hspec_k]
      unfold NonDet.mapMx
      change (stepSpec r.val >>= fun _ => NonDet.pure ()) σk = _
      have h1 : stepSpec r.val σk =
          ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) r.val) w.bv))}, False) := by
        dsimp only [stepSpec]
        cases hgv : fl4GicV3
        · rw [hgv] at hw_bv; simp only [Bool.false_eq_true, ↓reduceIte] at hw_bv ⊢
          change (NonDet.pure 0 >>= _) σk = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl, ← hw_bv]; exact hst
        · rw [hgv] at hw_bv; simp only [↓reduceIte] at hw_bv ⊢
          rw [nd_bind_oneSc (fl4VcpuGet_eqA r.val hkv_k), ← hw_bv]; exact hst
      rw [nd_bind_oneSc h1]; rfl
    have hr1 : (⟨BitVec.ofNat 64 (r.val + 1#u64.val)⟩ : U64).val = r.val + 1 := by
      change (BitVec.ofNat 64 (r.val + 1)).toNat = r.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hr1]; omega, by rw [hr1]; omega, _, by rw [hr1]; exact hstep_spec, Ik'⟩, by dsimp only; rw [hr1]; omega⟩
  · rw [if_neg hle_r, WP.spec_ok]
    have hreq : r.val = vrVgicAp1r3 + 1 := by
      have : ¬ r.val ≤ fl4_abi.consts.vcpu_reg.VGIC_AP1R3.val := hle_r; omega
    refine ⟨σk, ?_, Ik⟩
    unfold idxRange; rw [← hreq]; exact hspec_k

/-- Helper: `vcpu.read_state_to_frame_loop1` (VGIC LR0..15). -/
private theorem read_lrs_loop_invA {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc frame : U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {xv : Fl4SpecA64.Vcpu}
    (I1 : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1)
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hal : frame.val % 8 = 0)
    (hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j))
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ0)
    (hkv : σ0.kheap (specPtr vc) = some (.archObj (.vcpu xv)))
    (hSnap : ∀ i < 64, (L.mem s0 (vcpuRegWA vc i)).bv = fl4VcpuRegGet xv i)
    (hVcOff : ∀ i < 64, Aligned (vcpuRegWA vc i) ∧ ¬ FrameWinW frame (vcpuRegWA vc i)) :
    vcpu.read_state_to_frame_loop1 st s1 vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 ⦃ s2 =>
      ∃ σ2, (NonDet.mapMx (fun i => do
          let w ← if i < fl4NumLrs then fl4VcpuGet (specPtr vc) (vrVgicLr0 + i) else pure 0
          storeWordOffs (specPtr frame) (vrVgicLr0 + i) w) (List.range 16)) σ1 = ({((), σ2)}, False) ∧
        ReadInvA (L := L) s0 σ0 frame Bf s2 σ2 ⦄ := by
  unfold vcpu.read_state_to_frame_loop1
  have hnl : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
    change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
    rw [BitVec.toNat_ofNat]
    have hle : fl4NumLrs ≤ 16 := by unfold fl4NumLrs; dsimp only; split_ifs <;> omega
    exact Nat.mod_eq_of_lt (by omega)
  let stepSpec : Nat → SMonad Unit Unit := fun i => do
    let w ← if i < fl4NumLrs then fl4VcpuGet (specPtr vc) (vrVgicLr0 + i) else pure 0
    storeWordOffs (specPtr frame) (vrVgicLr0 + i) w
  let Inv : S × U64 → Prop := fun p =>
    p.2.val ≤ 16 ∧
    ∃ σk, NonDet.mapMx stepSpec (List.range p.2.val) σ1 = ({((), σk)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf p.1 σk
  let Post : S → Prop := fun s2 =>
    ∃ σ2, NonDet.mapMx stepSpec (List.range 16) σ1 = ({((), σ2)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf s2 σ2
  apply loop.spec_decr_nat (measure := fun p => 16 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by dsimp only; decide, σ1, by simp [NonDet.mapMx]; rfl, I1⟩
  rintro ⟨sk, i⟩ ⟨hle16, σk, hspec_k, Ik⟩
  dsimp only at hle16 ⊢; unfold vcpu.read_state_to_frame_loop1.body
  by_cases hi16 : i < 16#u64
  · have hilt : i.val < 16 := hi16
    have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
      rw [wa_valP]
      have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    have hr64 : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val < 64 := by rw [hr_val]; unfold vrVgicLr0; omega
    have hval_ok : (if i < ⟨BitVec.ofNat 64 fl4NumLrs⟩ then
          vcpu.reg_get st sk vc (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i) else ok 0#u64) =
        ok (if i.val < fl4NumLrs then L.mem sk (vcpuRegWA vc (vrVgicLr0 + i.val)) else 0#u64) := by
      by_cases hlt : i.val < fl4NumLrs
      · rw [if_pos (by change i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val; omega), if_pos hlt,
            vcpu_reg_get_u64_eqR sk vc _ hr64, hr_val]
      · rw [if_neg (by change ¬ i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val; omega), if_neg hlt]
    rw [if_pos hi16, lift_ok, bind_ok, hval_ok, bind_ok,
        u64_mul_okR (by rw [hr_val]; change (vrVgicLr0 + i.val) * 8 < 2 ^ 64; unfold vrVgicLr0; omega), bind_ok,
        lift_ok, bind_ok, L.write_eq, bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if i.val < fl4NumLrs then L.mem sk (vcpuRegWA vc (vrVgicLr0 + i.val)) else 0#u64
    have hmul : (⟨BitVec.ofNat 64 ((wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val * 8#u64.val)⟩ : U64) =
        ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩ := by
      congr 1; rw [hr_val]; congr 1; change (vrVgicLr0 + i.val) * 8 = 8 * (vrVgicLr0 + i.val); omega
    rw [hmul]
    obtain ⟨hst, Ik'⟩ := Ik.step hfit hal hBfAl hBfSpec huf (k := vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega) w
    have hkv_k : σk.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [Ik.kheap]; exact hkv
    have hw_bv : w.bv = if i.val < fl4NumLrs then fl4VcpuRegGet xv (vrVgicLr0 + i.val) else 0 := by
      dsimp only [w]
      by_cases hlt : i.val < fl4NumLrs
      · rw [if_pos hlt, if_pos hlt]
        rw [Ik.wr.mem_eq (hVcOff _ (by unfold vrVgicLr0; omega)).1 (hVcOff _ (by unfold vrVgicLr0; omega)).2]
        exact hSnap _ (by unfold vrVgicLr0; omega)
      · rw [if_neg hlt, if_neg hlt]; rfl
    have hstep_spec : NonDet.mapMx stepSpec (List.range (i.val + 1)) σ1 =
        ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + i.val)) w.bv))}, False) := by
      rw [List.range_succ, mapMx_appendR, nd_bind_oneSc hspec_k]
      unfold NonDet.mapMx
      change (stepSpec i.val >>= fun _ => NonDet.pure ()) σk = _
      have h1 : stepSpec i.val σk =
          ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + i.val)) w.bv))}, False) := by
        dsimp only [stepSpec]
        by_cases hlt : i.val < fl4NumLrs
        · rw [if_pos hlt] at hw_bv ⊢
          rw [nd_bind_oneSc (fl4VcpuGet_eqA (vrVgicLr0 + i.val) hkv_k), ← hw_bv]; exact hst
        · rw [if_neg hlt] at hw_bv ⊢
          change (NonDet.pure 0 >>= _) σk = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl, ← hw_bv]; exact hst
      rw [nd_bind_oneSc h1]; rfl
    have hi1 : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hi1]; omega, _, by rw [hi1]; exact hstep_spec, Ik'⟩, by dsimp only; rw [hi1]; omega⟩
  · rw [if_neg hi16, WP.spec_ok]
    have hieq : i.val = 16 := by have : ¬ i.val < 16 := hi16; omega
    exact ⟨σk, by rwa [← hieq], Ik⟩

/-- Helper: `vcpu.read_state_to_frame_loop2` (37 GPRs). -/
private theorem read_gprs_loop_invA {s0 s1 : S} {σ0 σ1 : Fl4SpecA64.State Unit}
    {vc frame : U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {xv : Fl4SpecA64.Vcpu}
    (I1 : ReadInvA (L := L) s0 σ0 frame Bf s1 σ1)
    (hfit : frame.val + 1024 ≤ 2 ^ 64) (hal : frame.val % 8 = 0)
    (hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j))
    (hBfSpec : ∀ bp ∈ Bf, bp.2 = specPtr bp.1)
    (huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ0)
    (hvt : xv.vcpuTcb = optRefA (L.mem s0 vc))
    (hTcb : L.mem s0 vc ≠ 0#u64 → ∃ xt, σ0.kheap (specPtr (L.mem s0 vc)) = some (.tcb xt) ∧
      (∀ i < 37, (L.mem s0 (wa (wa (L.mem s0 vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩)).bv =
        xt.tcbArch.tcbContext.userRegs (idxRegA i) ∧
        Aligned (wa (wa (L.mem s0 vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩) ∧
        ¬ FrameWinW frame (wa (wa (L.mem s0 vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩))) :
    vcpu.read_state_to_frame_loop2 st s1 (wa frame 512#u64) (L.mem s0 vc) 0#u64 ⦃ s2 =>
      ∃ σ2, (NonDet.mapMx (fun (i, r) => do
          let w ← match xv.vcpuTcb with | some t => asUser t (getRegister r) | none => pure 0
          storeWordOffs (specPtr frame) (64 + i) w)
          (List.range fl4UserRegs.length |>.zip fl4UserRegs)) σ1 = ({((), σ2)}, False) ∧
        ReadInvA (L := L) s0 σ0 frame Bf s2 σ2 ⦄ := by
  unfold vcpu.read_state_to_frame_loop2
  let stepSpec : Nat × Register → SMonad Unit Unit := fun (i, r) => do
    let w ← match xv.vcpuTcb with | some t => asUser t (getRegister r) | none => pure 0
    storeWordOffs (specPtr frame) (64 + i) w
  have hlen37 : fl4UserRegs.length = 37 := rfl
  let Inv : S × U64 → Prop := fun p =>
    p.2.val ≤ 37 ∧
    ∃ σk, NonDet.mapMx stepSpec ((List.range p.2.val).zip (fl4UserRegs.take p.2.val)) σ1 = ({((), σk)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf p.1 σk
  let Post : S → Prop := fun s2 =>
    ∃ σ2, NonDet.mapMx stepSpec (List.range fl4UserRegs.length |>.zip fl4UserRegs) σ1 = ({((), σ2)}, False) ∧
      ReadInvA (L := L) s0 σ0 frame Bf s2 σ2
  apply loop.spec_decr_nat (measure := fun p => 37 - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨by dsimp only; decide, σ1, by simp [NonDet.mapMx]; rfl, I1⟩
  rintro ⟨sk, i⟩ ⟨hle37, σk, hspec_k, Ik⟩
  dsimp only at hle37 ⊢; unfold vcpu.read_state_to_frame_loop2.body
  have hcnt : layout.reg.COUNT = 37#u64 := by unfold layout.reg.COUNT; rfl
  rw [hcnt]
  by_cases hi37 : i < 37#u64
  · have hilt : i.val < 37 := hi37
    have hval_ok : (if L.mem s0 vc != 0#u64 then obj.Tcb.reg st (L.mem s0 vc) sk i else ok 0#u64) =
        ok (if L.mem s0 vc ≠ 0#u64 then L.mem sk (wa (wa (L.mem s0 vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i.val)⟩) else 0#u64) := by
      by_cases ht0 : L.mem s0 vc = 0#u64
      · have hne : (L.mem s0 vc != 0#u64) = false := by rw [ht0]; rfl
        rw [hne, if_neg (by decide), if_neg (not_not.mpr ht0)]
      · have hne : (L.mem s0 vc != 0#u64) = true := bne_iff_ne.mpr ht0
        rw [hne, if_pos rfl, if_pos ht0]
        unfold obj.Tcb.reg
        rw [lift_ok, bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq]
        congr 2; congr 1; apply UScalar.eq_of_val_eq
        have h8 : (8#u64 : U64).val = 8 := rfl
        have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        change (core.num.U64.wrapping_mul i 8#u64).val = (⟨BitVec.ofNat 64 (8 * i.val)⟩ : U64).val
        rw [core.num.U64.wrapping_mul_val_eq, h8, hs]
        show (i.val * 8) % 2 ^ 64 = (BitVec.ofNat 64 (8 * i.val)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_pos hi37, hval_ok, bind_ok,
        u64_mul_okR (by change i.val * 8 < 2 ^ 64; omega), bind_ok, lift_ok, bind_ok, L.write_eq, bind_ok,
        u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
    set w : U64 := if L.mem s0 vc ≠ 0#u64 then
      L.mem sk (wa (wa (L.mem s0 vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i.val)⟩) else 0#u64
    have haddr : wa (wa frame 512#u64) ⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ =
        wa frame ⟨BitVec.ofNat 64 (8 * (64 + i.val))⟩ := by
      apply UScalar.eq_of_val_eq
      have h512 : (512#u64 : U64).val = 512 := rfl
      have hm1 : (⟨BitVec.ofNat 64 (i.val * 8#u64.val)⟩ : U64).val = i.val * 8 := by
        show (BitVec.ofNat 64 (i.val * 8)).toNat = i.val * 8
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have e1 : (wa frame 512#u64).val = frame.val + 512 := by rw [wa_valm, h512]; exact Nat.mod_eq_of_lt (by omega)
      rw [wa_valm, e1, hm1, frame_word_valA hfit (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr]
    obtain ⟨hst, Ik'⟩ := Ik.step hfit hal hBfAl hBfSpec huf (k := 64 + i.val) (by omega) w
    have hstep_spec : NonDet.mapMx stepSpec ((List.range (i.val + 1)).zip (fl4UserRegs.take (i.val + 1))) σ1 =
        ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) (64 + i.val)) w.bv))}, False) := by
      have hzip : (List.range (i.val + 1)).zip (fl4UserRegs.take (i.val + 1)) =
          ((List.range i.val).zip (fl4UserRegs.take i.val)) ++ [(i.val, idxRegA i.val)] := by
        rw [List.range_succ, List.take_succ_eq_append_getElem (by rw [hlen37]; omega),
            List.zip_append (by rw [List.length_range, List.length_take, hlen37]; omega),
            fl4UserRegs_getElemR i.val hilt]; rfl
      rw [hzip, mapMx_appendR, nd_bind_oneSc hspec_k]
      unfold NonDet.mapMx
      change (stepSpec (i.val, idxRegA i.val) >>= fun _ => NonDet.pure ()) σk = _
      have h1 : stepSpec (i.val, idxRegA i.val) σk =
          ({((), setUm σk (storeMem σk.machineState.underlyingMemory (bufAddr (specPtr frame) (64 + i.val)) w.bv))}, False) := by
        dsimp only [stepSpec]
        by_cases ht0 : L.mem s0 vc = 0#u64
        · have hvn : xv.vcpuTcb = none := by rw [hvt, ht0]; unfold optRefA; simp
          have hw0 : w.bv = 0 := by dsimp only [w]; rw [if_neg (not_not.mpr ht0)]; rfl
          rw [hvn, hw0]
          change (NonDet.pure 0 >>= _) σk = _
          rw [nd_bind_oneSc (m := NonDet.pure 0) rfl, ← hw0]; exact hst
        · have hvs : xv.vcpuTcb = some (specPtr (L.mem s0 vc)) := by rw [hvt]; unfold optRefA; simp [ht0]
          obtain ⟨xt, hkt, hregs⟩ := hTcb ht0
          obtain ⟨hrv, hral, hroff⟩ := hregs i.val hilt
          have hkt_k : σk.kheap (specPtr (L.mem s0 vc)) = some (.tcb xt) := by rw [Ik.kheap]; exact hkt
          have hwbv : w.bv = xt.tcbArch.tcbContext.userRegs (idxRegA i.val) := by
            dsimp only [w]; rw [if_pos ht0, Ik.wr.mem_eq hral hroff]; exact hrv
          rw [hvs]; dsimp only
          rw [nd_bind_oneSc (asUser_getReg_eqR hkt_k (idxRegA i.val)), ← hwbv]; exact hst
      rw [nd_bind_oneSc h1]; rfl
    have hi1 : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
      change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hi1]; omega, _, by rw [hi1]; exact hstep_spec, Ik'⟩, by dsimp only; rw [hi1]; omega⟩
  · rw [if_neg hi37, WP.spec_ok]
    have hieq : i.val = 37 := by have : ¬ i.val < 37 := hi37; omega
    refine ⟨σk, ?_, Ik⟩
    rw [hieq, ← hlen37, List.take_length] at hspec_k; exact hspec_k

set_option maxHeartbeats 800000 in
/-- **`vcpu.read_state_to_frame` refinement on `JStage3VcpuCoreA`** (serves both `JStage3TA`
and `JStage3A` without requiring `SActA σ`). -/
theorem vcpu_read_state_to_frame_coreA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar)
    {vc : U64} (hvc : vc ∈ Z.V)
    {y ptr : U64} {sz : capability.FrameSize} {mp ept : Bool} {asid va bits offset : U64}
    (hy : y ∈ OS)
    (hcap : capA st s y = .Frame ptr sz capability.VM_READ_WRITE false mp ept asid va)
    (hbits : capability.FrameSize.bits sz = ok bits)
    (hoff64 : offset &&& 63#u64 = 0#u64)
    (hoff_lt : offset.val < 2 ^ bits.val)
    (hoff_sz : 2 ^ bits.val - offset.val ≥ 1024)
    (mask : U64) :
    let frame := wa ptr offset
    vcpu.read_state_to_frame st ar s a vc frame mask ⦃ s' =>
      ∃ σ' : Fl4SpecA64.State Unit,
        fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) ∧
        JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z OS Bf s' σ' ∧
        Clock a σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        σ'.kheap = σ.kheap ∧
        L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        OSKeep st OS s s' ∧
        WritesIn st s s' (VcpuWrNoStA st Z OS s) ∧
        VcpuSpecStepA H σ σ' ∧
        (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o)) ∧
        (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa u o) = L.mem s (wa u o)) ∧
        FrKeepA st OS s σ s' σ' ⦄ := by
  dsimp only
  set frame := wa ptr offset
  obtain ⟨Pt, Ub, vr, arm, -, fo, -, frub, ubal, vcub, -⟩ := J7FrA.fr (st := st) _ _ _ _ _ _ J.j7
  have hpH : H ptr = some (.other bits.val) := fo y hy ptr sz capability.VM_READ_WRITE mp ept asid va hcap bits hbits
  have hptrFit := J.ent.heap.fits ptr (.other bits.val) hpH
  have hptrAl := J.ent.heap.align ptr (.other bits.val) hpH
  simp only [HKind.bits] at hptrFit hptrAl
  have hbits12 : 12 ≤ bits.val := by
    cases sz <;> simp [capability.FrameSize.bits] at hbits <;> subst hbits <;> decide
  have hpow8 : 8 ∣ 2 ^ bits.val := by
    have : 2 ^ 3 ∣ 2 ^ bits.val := Nat.pow_dvd_pow 2 (by omega)
    exact this
  have hptr8 : ptr.val % 8 = 0 := by
    have : 8 ∣ ptr.val := Nat.dvd_trans hpow8 (Nat.dvd_of_mod_eq_zero hptrAl)
    exact Nat.mod_eq_zero_of_dvd this
  have hoff8 : offset.val % 8 = 0 := by
    have h64 : offset.val % 64 = 0 := by
      have hm : offset.val &&& 63 = offset.val % 64 := by
        simpa using Nat.and_two_pow_sub_one_eq_mod offset.val 6
      have h0 : (offset &&& 63#u64).val = 0 := by rw [hoff64]; rfl
      have hand : (offset &&& 63#u64).val = offset.val &&& 63 := by
        change (offset.bv &&& (63#64 : BitVec 64)).toNat = offset.val &&& 63
        rw [BitVec.toNat_and]; rfl
      omega
    omega
  have hfrVal : frame.val = ptr.val + offset.val := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hfit : frame.val + 1024 ≤ 2 ^ 64 := by omega
  have hal : frame.val % 8 = 0 := by rw [hfrVal]; omega
  have hFwWr : ∀ b, FrameWinW frame b → VcpuWrNoStA st Z OS s b := by
    rintro b ⟨k, hk, rfl⟩
    have hval := frame_word_valA hfit hk
    exact Or.inr (Or.inr ⟨y, hy, ptr, sz, capability.VM_READ_WRITE, mp, ept, asid, va, bits,
      hcap, hbits, frame_word_alA hfit hal hk, by omega, by omega⟩)
  have hFwUb : ∀ b, FrameWinW frame b → b ∈ Ub := by
    rintro b ⟨k, hk, rfl⟩
    have hval := frame_word_valA hfit hk
    exact frub y hy ptr sz _ mp ept asid va hcap bits hbits _ (frame_word_alA hfit hal hk) (by omega) (by omega)
  have huf : ∀ k < 128, inUserFrame (bufAddr (specPtr frame) k) σ := by
    intro k hk
    have hsp : specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) = bufAddr (specPtr frame) k :=
      specPtr_wa_wordA (by omega)
    rw [← hsp]
    have hval := frame_word_valA hfit hk
    have hsz_eq : pageBitsForSize (frameSizeOfA sz) = bits.val := by
      cases sz <;> simp [capability.FrameSize.bits] at hbits <;> subst hbits <;> decide
    have hbits_le30 : bits.val ≤ 30 := by
      cases sz <;> simp [capability.FrameSize.bits] at hbits <;> subst hbits <;> decide
    have hdev_k := R6.userFr y hy ptr sz capability.VM_READ_WRITE mp ept asid va hcap
    refine ⟨frameSizeOfA sz, ?_⟩
    rw [hsz_eq]
    have hmask_eq : specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) &&& ~~~Fl4SpecA64.mask bits.val = specPtr ptr := by
      have hp_al : (specPtr ptr).toNat % 2 ^ bits.val = 0 := by
        unfold specPtr
        have hsh : pptrShiftA.toNat % 2 ^ bits.val = 0 := by
          have hd : 2 ^ bits.val ∣ 2 ^ 30 := Nat.pow_dvd_pow 2 hbits_le30
          have hsh30 : 2 ^ 30 ∣ pptrShiftA.toNat := by decide
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd hsh30)
        rw [BitVec.toNat_add]
        have h264 : 2 ^ bits.val ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.mod_mod_of_dvd _ h264, Nat.add_mod]
        have hptr_mod : ptr.bv.toNat % 2 ^ bits.val = 0 := hptrAl
        rw [hptr_mod, hsh]; simp
      have hsp_add : specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩) =
          specPtr ptr + BitVec.ofNat 64 (offset.val + 8 * k) := by
        have hwf : wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ = wa ptr ⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ := by
          apply UScalar.eq_of_val_eq
          have hd : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
            show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hval, hfrVal, wa_valm, hd, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hwf]; unfold specPtr
        have hadd : (wa ptr ⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩).bv =
            ptr.bv + BitVec.ofNat 64 (offset.val + 8 * k) := by
          apply BitVec.eq_of_toNat_eq
          have hd : (⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩ : U64).val = offset.val + 8 * k := by
            show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          change (wa ptr ⟨BitVec.ofNat 64 (offset.val + 8 * k)⟩).val = _
          rw [wa_valm, hd, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : offset.val + 8 * k < 2 ^ 64),
              Nat.mod_eq_of_lt (by change ptr.val + (offset.val + 8 * k) < 2 ^ 64; omega)]
          exact (Nat.mod_eq_of_lt (by change ptr.val + (offset.val + 8 * k) < 2 ^ 64; omega)).symm
        rw [hadd, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (offset.val + 8 * k)) pptrShiftA, ← BitVec.add_assoc]
      rw [hsp_add]
      set p := specPtr ptr
      set d := offset.val + 8 * k
      have hd_lt : d < 2 ^ bits.val := by omega
      have hp_div : p.toNat = (p.toNat / 2 ^ bits.val) * 2 ^ bits.val := by
        have hdm := Nat.div_add_mod p.toNat (2 ^ bits.val)
        rw [hp_al, Nat.add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hpd_lt : p.toNat + d < 2 ^ 64 := by
        have hp_lt : p.toNat < 2 ^ 64 := p.isLt
        have h264 : 2 ^ bits.val ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
        have hle : p.toNat + 2 ^ bits.val ≤ 2 ^ 64 := by
          obtain ⟨q, hq⟩ := h264
          have hq' : q * 2 ^ bits.val = 2 ^ 64 := by rw [Nat.mul_comm]; exact hq.symm
          have hltq : p.toNat / 2 ^ bits.val < q := by
            by_contra hge; push_neg at hge
            have hmul : q * 2 ^ bits.val ≤ (p.toNat / 2 ^ bits.val) * 2 ^ bits.val := Nat.mul_le_mul_right _ hge
            omega
          have hstep : (p.toNat / 2 ^ bits.val + 1) * 2 ^ bits.val ≤ q * 2 ^ bits.val := Nat.mul_le_mul_right _ hltq
          rw [Nat.add_mul, Nat.one_mul, ← hp_div, hq'] at hstep; exact hstep
        omega
      have hmv : (Fl4SpecA64.mask bits.val : Word).toNat = 2 ^ bits.val - 1 := by
        cases sz <;> simp [capability.FrameSize.bits] at hbits <;> subst hbits <;> decide
      apply BitVec.eq_of_getLsbD_eq
      intro j hj64
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hj64, decide_true, Bool.true_and]
      have hmt : (Fl4SpecA64.mask bits.val : Word).getLsbD j = decide (j < bits.val) := by
        change (Fl4SpecA64.mask bits.val : Word).toNat.testBit j = _
        rw [hmv, Nat.testBit_two_pow_sub_one]
      rw [hmt]
      by_cases hj : j < bits.val
      · simp only [hj, decide_true, Bool.not_true, Bool.and_false]
        symm; change p.toNat.testBit j = false
        rw [hp_div, Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hj]
      · simp only [hj, decide_false, Bool.not_false, Bool.and_true]
        change (p + BitVec.ofNat 64 d).toNat.testBit j = p.toNat.testBit j
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt hpd_lt,
            hp_div, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hd_lt, Nat.testBit_two_pow_mul]
        simp [hj, show bits.val ≤ j by omega]
    rw [hmask_eq]; exact hdev_k
  have hBfAl : ∀ bp ∈ Bf, ∀ j : U64, j.val < 128 → Aligned (bufW bp.1 j) := fun bp hbp j hj =>
    J.iplaced.e.balign (bufW bp.1 j) ⟨bp, hbp, j, hj, rfl⟩
  obtain ⟨xv, hkv, hvt, -⟩ := J.j.2.1.obj vc hvc
  have hvcH : H vc = some (.other 12) := arm.vh vc hvc
  have hvcFit := J.ent.heap.fits vc (.other 12) hvcH
  have hvcAl := J.ent.heap.align vc (.other 12) hvcH
  simp only [HKind.bits] at hvcFit hvcAl
  have hSnap0 : ∀ i < 64, (L.mem s (vcpuRegWA vc i)).bv = fl4VcpuRegGet xv i :=
    (R6.snap.snap vc hvc xv hkv).1
  have hVcOff : ∀ i < 64, Aligned (vcpuRegWA vc i) ∧ ¬ FrameWinW frame (vcpuRegWA vc i) := fun i hi => by
    have ho : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := by
      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have ev : (vcpuRegWA vc i).val = vc.val + (64 + 8 * i) := by
      unfold vcpuRegWA vcpuRegOffA; rw [wa_valm, ho]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by show (vcpuRegWA vc i).val % 8 = 0; rw [ev]; omega, fun hfw =>
      vcub (vcpuRegWA vc i) ⟨vc, hvc, ⟨BitVec.ofNat 64 (64 + 8 * i)⟩, by omega, by omega, rfl⟩ (hFwUb _ hfw)⟩
  have hVcHdrOff : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → Aligned (wa vc o) ∧ ¬ FrameWinW frame (wa vc o) :=
    fun o ho1 ho8 => by
      have ev : (wa vc o).val = vc.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by show (wa vc o).val % 8 = 0; rw [ev]; omega, fun hfw =>
        vcub (wa vc o) ⟨vc, hvc, o, ho1, ho8, rfl⟩ (hFwUb _ hfw)⟩
  have hTcb : L.mem s vc ≠ 0#u64 → ∃ xt, σ.kheap (specPtr (L.mem s vc)) = some (.tcb xt) ∧
      (∀ i < 37, (L.mem s (wa (wa (L.mem s vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩)).bv =
        xt.tcbArch.tcbContext.userRegs (idxRegA i) ∧
        Aligned (wa (wa (L.mem s vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩) ∧
        ¬ FrameWinW frame (wa (wa (L.mem s vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩)) := by
    intro ht0
    have htT : L.mem s vc ∈ Z.T := (J.vcRun.vtcb vc hvc).resolve_left ht0
    obtain ⟨xt, hkt, hrel⟩ := J.ep.tcb (L.mem s vc) htT
    have htH : H (L.mem s vc) = some .tcb := show L.mem s vc ∈ H.tcbs by rw [J.tcbs]; exact htT
    have htFit := J.ent.heap.fits _ .tcb htH; change (L.mem s vc).val + 4096 ≤ 2 ^ 64 at htFit
    have htAl := J.ent.heap.align _ .tcb htH; change (L.mem s vc).val % 4096 = 0 at htAl
    have hne_tp : L.mem s vc ≠ ptr := fun e => by rw [e, hpH] at htH; cases htH
    have hdisj := J.ent.heap.disj _ .tcb ptr (.other bits.val) htH hpH hne_tp
    change (L.mem s vc).val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ (L.mem s vc).val at hdisj
    refine ⟨xt, hkt, fun i hi => ?_⟩
    have h256 : layout.tcb.REGS.val = 256 := by unfold layout.tcb.REGS; rfl
    have h8i : (⟨BitVec.ofNat 64 (8 * i)⟩ : U64).val = 8 * i := by
      show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have e1 : (wa (L.mem s vc) layout.tcb.REGS).val = (L.mem s vc).val + 256 := by
      rw [wa_valm, h256]; exact Nat.mod_eq_of_lt (by omega)
    have ev : (wa (wa (L.mem s vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩).val = (L.mem s vc).val + (256 + 8 * i) := by
      rw [wa_valm, e1, h8i, Nat.mod_eq_of_lt (by omega)]; omega
    have hreg_eq : (L.mem s (wa (wa (L.mem s vc) layout.tcb.REGS) ⟨BitVec.ofNat 64 (8 * i)⟩)).bv =
        xt.tcbArch.tcbContext.userRegs (idxRegA i) := by
      have h1 := hrel.regs (idxRegA i)
      have hri := regIdxA_idxRegR i hi
      unfold Endp.regA at h1
      have hmul : core.num.U64.wrapping_mul (regIdxA (idxRegA i)) 8#u64 = ⟨BitVec.ofNat 64 (8 * i)⟩ := by
        rw [hri]; apply UScalar.eq_of_val_eq
        have h8 : (8#u64 : U64).val = 8 := rfl
        have hi_v : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := by
          show (BitVec.ofNat 64 i).toNat = i; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [core.num.U64.wrapping_mul_val_eq, hi_v, h8]
        show (i * 8) % UScalar.size UScalarTy.U64 = (BitVec.ofNat 64 (8 * i)).toNat
        rw [BitVec.toNat_ofNat]
        have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size_def, U64.numBits]
        rw [hs, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmul] at h1; exact h1
    refine ⟨hreg_eq, by show _ % 8 = 0; rw [ev]; omega, fun ⟨k, hk, heq⟩ => ?_⟩
    have hv2 := congrArg UScalar.val heq
    rw [ev, frame_word_valA hfit hk] at hv2; omega
  have hBfSpec := R6.bfSpec
  -- Lift final `ReadInvA` to `JStage3VcpuCoreA` in one shot via `JStage3VcpuCoreA.of_vcpuStepA`.
  have hFinish : ∀ s' σ',
      fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) →
      ReadInvA (L := L) s σ frame Bf s' σ' →
      ∃ σ' : Fl4SpecA64.State Unit,
        fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) ∧
        JStage3VcpuCoreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z OS Bf s' σ' ∧
        Clock a σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        σ'.kheap = σ.kheap ∧
        L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        OSKeep st OS s s' ∧
        WritesIn st s s' (VcpuWrNoStA st Z OS s) ∧
        VcpuSpecStepA H σ σ' ∧
        (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o)) ∧
        (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa u o) = L.mem s (wa u o)) ∧
        FrKeepA st OS s σ s' σ' := by
    intro s' σ' hsp I'
    have hw : WritesIn st s s' (VcpuWrNoStA st Z OS s) := I'.wr.mono hFwWr
    have hHS : VcpuSpecStepA H σ σ' := by
      have heq := I'.eqUm
      refine ⟨by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
              by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
              by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
              by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
              by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl,
              by rw [heq]; rfl, by rw [heq]; rfl, by rw [heq]; rfl, fun p => Or.inl (by rw [heq]; rfl), fun p hp => ?_⟩
      by_cases hin : ∃ k < 128, frame.val + 8 * k ≤ (fl4Ptr p).val ∧
          (fl4Ptr p).val < frame.val + 8 * k + 8
      · obtain ⟨k, hk, h1, h2⟩ := hin
        exact ⟨ptr, bits.val, hpH, by omega, by omega⟩
      · exact absurd (I'.umOff p (fun k hk h => hin ⟨k, hk, h⟩)) hp
    have osk := osKeep_of_vcpuWrCoreA J R6.vcOS R6.frOff hw
    have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
      unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
    have hVcEq : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := by
      intro v hv o ho1 ho8
      have hvH : H v = some (.other 12) := arm.vh v hv
      have hvf := J.ent.heap.fits v _ hvH; have hva := J.ent.heap.align v _ hvH
      simp only [HKind.bits] at hvf hva
      have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact I'.wr.mem_eq (by show _ % 8 = 0; rw [ev]; omega) fun hfw =>
        vcub (wa v o) ⟨v, hv, o, ho1, ho8, rfl⟩ (hFwUb _ hfw)
    have hTcbEq : ∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa u o) = L.mem s (wa u o) := by
      intro u hu o ho1 ho8
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have huf' := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at huf'
      have hua' := J.ent.heap.align u .tcb huH; change u.val % 4096 = 0 at hua'
      have hne_up : u ≠ ptr := fun e => by rw [e, hpH] at huH; cases huH
      have hd := J.ent.heap.disj u .tcb ptr (.other bits.val) huH hpH hne_up
      change u.val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ u.val at hd
      have ev : (wa u o).val = u.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact I'.wr.mem_eq (by show _ % 8 = 0; rw [ev]; omega) fun ⟨k, hk, heq⟩ => by
        have hv2 := congrArg UScalar.val heq; rw [ev, frame_word_valA hfit hk] at hv2; omega
    have hwa0 : ∀ x : U64, wa x 0#u64 = x := fun x => by
      apply UScalar.eq_of_val_eq
      have h0v : (0#u64 : U64).val = 0 := rfl
      rw [wa_valm, h0v, Nat.add_zero]; exact Nat.mod_eq_of_lt x.hBounds
    have hVcCore : VcpuCoreA (L := L) Z s' σ' := by
      refine ⟨fun v hv => ?_, ?_, fun t ht => ?_, fun y hy v hc => ?_⟩
      · obtain ⟨x0, hk0, hvt0, hrc0⟩ := J.j.2.1.obj v hv
        have h0 := hVcEq v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega)
        rw [hwa0] at h0
        have h24 := hVcEq v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)
        exact ⟨x0, by rw [I'.kheap]; exact hk0, by rw [h0]; exact hvt0, by rw [h24]; exact hrc0⟩
      · intro p x hxp; exact J.j.2.1.back p x (by rwa [I'.kheap] at hxp)
      · obtain ⟨xt, hkt, hv0, hr0⟩ := J.j.2.1.tcb t ht
        have h3664 := hTcbEq t ht 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)
        have h3672 := hTcbEq t ht 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
        exact ⟨xt, by rw [I'.kheap]; exact hkt, by rw [h3664]; exact hv0, by unfold runVcpuA; rw [h3672]; exact hr0⟩
      · have hyOS : y ∈ OS := J.j5.2.1 y hy
        have hc0 : capAtA (L.mem s) y = .Vcpu v := by
          rw [capAtA_eq, ← capE y hyOS, ← capAtA_eq]; exact hc
        exact J.j.2.1.cap y hy v hc0
    have hVcRun : VcRunA st Z.T Z.V s' := by
      refine ⟨fun t ht => by
          rw [hTcbEq t ht 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)]
          exact J.vcRun.tcb t ht,
        fun v hv => by
          rw [hVcEq v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)]
          exact J.vcRun.vcpu v hv,
        fun v hv => by
          have h0 := hVcEq v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega)
          rw [hwa0] at h0; rw [h0]; exact J.vcRun.vtcb v hv,
        fun t ht => by
          unfold runVcpuA
          rw [hTcbEq t ht 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)]
          exact J.vcRun.run t ht,
        fun t ht h => by
          rw [hTcbEq t ht 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)] at h
          unfold runVcpuA
          rw [hTcbEq t ht 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)]
          exact J.vcRun.disj t ht h⟩
    have hRunVcpu : RunVcpuInv st Z.T s' := fun t ht => by
      have hst := hTcbEq t ht 3328#u64 (by change 3328 < 4096; omega) (by change 3328 % 8 = 0; omega)
      have hrv := hTcbEq t ht 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)
      intro h
      unfold runVcpuA at h; rw [hrv] at h
      have h0 := J.runVcpu t ht h
      rw [stA_eq] at h0 ⊢; rwa [hst]
    have hEpTcb : ∀ u ∈ Z.T, ∃ x, σ'.kheap (specPtr u) = some (.tcb x) ∧ TcbRelE Rp (L.mem s') u x := by
      intro u hu
      obtain ⟨x, hku, hrel⟩ := J.ep.tcb u hu
      have huH : H u = some .tcb := show u ∈ H.tcbs by rw [J.tcbs]; exact hu
      have huf' := J.ent.heap.fits u .tcb huH; change u.val + 4096 ≤ 2 ^ 64 at huf'
      have hne_up : u ≠ ptr := fun e => by rw [e, hpH] at huH; cases huH
      have hd := J.ent.heap.disj u .tcb ptr (.other bits.val) huH hpH hne_up
      change u.val + 4096 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ u.val at hd
      refine ⟨x, by rw [I'.kheap]; exact hku, hrel.frame (J.sq.tcbs u huH) fun a h8 ha => ?_⟩
      have hlo := ha.1; have hhi := ha.2; unfold TOffN at hhi
      exact I'.wr.mem_eq h8 fun ⟨k, hk, heq⟩ => by
        have hv2 := congrArg UScalar.val heq; rw [frame_word_valA hfit hk] at hv2; omega
    have hDeadVcpu : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → ∀ x, σ'.kheap (specPtr v) = some (.archObj (.vcpu x)) →
        x.vcpuTcb = none := fun v hv hd x hx =>
      J.deadExt.vcpu v hv (fun u hu => by rw [← capE u hu]; exact hd u hu) x (by rwa [I'.kheap] at hx)
    have hDeadTvcpu : ∀ t ∈ Z.T, DeadA st OS .tcb s' t → L.mem s' (wa t 3664#u64) = 0#u64 := fun t ht hd => by
      rw [hTcbEq t ht 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)]
      exact J.deadExt.tvcpu t ht (fun u hu => by rw [← capE u hu]; exact hd u hu)
    have hDeadVcRun : ∀ v ∈ Z.V, DeadA st OS .vcpu s' v → L.mem s' (wa v 24#u64) = 0#u64 := fun v hv hd => by
      rw [hVcEq v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)]
      exact J.deadExt.vcDeadRun v hv (fun u hu => by rw [← capE u hu]; exact hd u hu)
    have hZombNoVc : ZombieTcbNoVcpuA st OS s' := fun z hz u num hzcap => by
      have hz0 : capA st s z = .Zombie u capability.ZOMBIE_TCB num := by rw [← capE z hz]; exact hzcap
      have huT : u ∈ Z.T := by rw [← J.tcbs]; exact J.zombieTcb z hz u num hz0
      rw [hTcbEq u huT 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)]
      exact J.zombieNoVcpu z hz u num hz0
    have J' := JStage3VcpuCoreA.of_vcpuStepA J R6 hw hHS J.j.1.ar
      (fun b hb => hw.mem_eq (J.vsOk.al b hb) (utVs_off_vcpuWrCoreA J hb))
      hVcCore hVcRun hRunVcpu hEpTcb I'.buf hDeadVcpu hDeadTvcpu hDeadVcRun hZombNoVc
    have hSV' := SchedValidA.of_vcpuStepA hSV hHS
    have hSnap' := VcpuStateSnapA.of_vcpuStepCoreA J R6.snap hw hHS fun v hv => by
      rw [hVcEq v hv 8#u64 (by change 8 < 4096; omega) (by change 8 % 8 = 0; omega)]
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
      refine ⟨hSnap', fun u hu => ?_, fun v hv => ?_, fun v hv hv0 => ?_, fun u hu hu0 => ?_,
        R6.vcOS, hFrOff', hUserFr', hFrTh', R6.bfSpec⟩
      · rw [hTcbEq u hu 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)]
        intro hne
        have hvV := (J.vcRun.tcb u hu).resolve_left hne
        have h0 := hVcEq _ hvV 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega)
        rw [hwa0] at h0; rw [h0]; exact R6.vcSym1 u hu hne
      · rw [hVcEq v hv 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)]
        intro hne
        have huT := (J.vcRun.vcpu v hv).resolve_left hne
        unfold runVcpuA
        rw [hTcbEq _ huT 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)]
        exact R6.vcSym2 v hv hne
      · have h0 := hVcEq v hv 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega)
        rw [hwa0] at h0; rw [h0] at hv0 ⊢
        have huT := (J.vcRun.vtcb v hv).resolve_left hv0
        rw [hTcbEq _ huT 3664#u64 (by change 3664 < 4096; omega) (by change 3664 % 8 = 0; omega)]
        exact R6.vcBack v hv hv0
      · unfold runVcpuA at hu0 ⊢
        rw [hTcbEq u hu 3672#u64 (by change 3672 < 4096; omega) (by change 3672 % 8 = 0; omega)] at hu0 ⊢
        have hvV := (J.vcRun.run u hu).resolve_left (by unfold runVcpuA; exact hu0)
        unfold runVcpuA at hvV
        rw [hVcEq _ hvV 24#u64 (by change 24 < 4096; omega) (by change 24 % 8 = 0; omega)]
        exact R6.runBack u hu (by unfold runVcpuA; exact hu0)
    have hts : σ'.machineState.timeState = σ.machineState.timeState := by rw [I'.eqUm]; rfl
    have hlm : σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime := by rw [I'.eqUm]; rfl
    exact ⟨σ', hsp, J', hSV', hR6', hClFr a σ.machineState σ'.machineState hCl hts hlm,
      hts, hlm, I'.kheap, hw.1, hw.2.1, osk, hw, hHS, hVcEq, hTcbEq,
      capE, fun c cal _ h => I'.ag c cal h⟩
  -- Now run `vcpu.read_state_to_frame` under `ReadInvA`!
  have I0 : ReadInvA (L := L) s σ frame Bf s σ := ReadInvA.refl J.ep.buf
  refine WP.spec_mono (P₀ := fun s' =>
      ∃ σ', fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) ∧
        ReadInvA (L := L) s σ frame Bf s' σ') ?_ (fun s' ⟨σ', hsp, I'⟩ => hFinish s' σ' hsp I')
  unfold vcpu.read_state_to_frame
  by_cases hm0 : mask = 0#u64
  · rw [if_pos hm0, WP.spec_ok]
    refine ⟨σ, ?_, I0⟩
    subst hm0
    unfold fl4ReadStateToFrame NonDet.when smEl1 smHyp smTimer smVgic smVgicLr smGprs
    have hz : ∀ c : Word, (0 : Word) &&& c = 0 := fun _ => BitVec.zero_and
    rw [show U64.bv 0#u64 = (0 : Word) from rfl]
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl,
        nd_bind_oneSc (m := NonDet.pure ()) rfl, nd_bind_oneSc (m := NonDet.pure ()) rfl]; rfl
  · rw [if_neg hm0]
    -- Trailing GPRS block (shared across all 3 VGIC branches)
    have hGprs_step : ∀ (sG : S) (σG : State Unit) (IG : ReadInvA (L := L) s σ frame Bf sG σG),
        (do
          let i13 ← fl4_abi.consts.vcpu_state_mask.GPRS
          let i14 ← lift (mask &&& i13)
          if i14 != 0#u64 then do
            let i15 ← 64#u64 * 8#u64
            let gprs_base ← lift (wa frame i15)
            let i16 ← lift (wa vc vcpu.TCB)
            let t_ptr ← st.read sG i16
            vcpu.read_state_to_frame_loop2 st sG gprs_base t_ptr 0#u64
          else ok sG) ⦃ s' =>
          ∃ σ', (NonDet.when (mask.bv &&& smGprs ≠ 0) do
              let v ← getVcpu (specPtr vc)
              NonDet.mapMx (fun (i, r) => do
                let w ← match v.vcpuTcb with | some t => asUser t (getRegister r) | none => pure 0
                storeWordOffs (specPtr frame) (64 + i) w)
                (List.range fl4UserRegs.length |>.zip fl4UserRegs)) σG = ({((), σ')}, False) ∧
            ReadInvA (L := L) s σ frame Bf s' σ' ⦄ := by
      intro sG σG IG
      rw [sm_gprs_okR, bind_ok, lift_ok, bind_ok]
      by_cases hg : (mask &&& 16#u64 != 0#u64) = true
      · have hgb : mask.bv &&& smGprs ≠ 0 := fun e => by
          have : mask &&& 16#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at hg
        rw [if_pos hg, u64_mul_okR (by decide), bind_ok, lift_ok, bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
        have hwa0 : wa vc vcpu.TCB = vc := by
          apply UScalar.eq_of_val_eq
          have h0v : vcpu.TCB.val = 0 := by unfold vcpu.TCB; rfl
          rw [wa_valm, h0v, Nat.add_zero]; exact Nat.mod_eq_of_lt vc.hBounds
        have hmul512 : (⟨BitVec.ofNat 64 (64#u64.val * 8#u64.val)⟩ : U64) = 512#u64 := rfl
        rw [hwa0, hmul512]
        have hvc0_eq : L.mem sG vc = L.mem s vc := by
          have h0 := hVcHdrOff 0#u64 (by change 0 < 4096; omega) (by change 0 % 8 = 0; omega)
          have hwa0' : wa vc 0#u64 = vc := by
            apply UScalar.eq_of_val_eq
            have h0v : (0#u64 : U64).val = 0 := rfl
            rw [wa_valm, h0v, Nat.add_zero]; exact Nat.mod_eq_of_lt vc.hBounds
          rw [hwa0'] at h0; exact IG.wr.mem_eq h0.1 h0.2
        rw [hvc0_eq]
        have hkvG : σG.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [IG.kheap]; exact hkv
        refine WP.spec_mono (read_gprs_loop_invA IG hfit hal hBfAl hBfSpec huf hvt hTcb) ?_
        rintro s' ⟨σ', hsp', I'⟩
        refine ⟨σ', ?_, I'⟩
        unfold NonDet.when; rw [if_pos hgb, nd_bind_oneSc (getVcpu_eqA hkvG)]; exact hsp'
      · have hgb : ¬ (mask.bv &&& smGprs ≠ 0) := fun hne => hg (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg hg, WP.spec_ok]
        exact ⟨σG, by unfold NonDet.when; rw [if_neg hgb]; rfl, IG⟩
    -- Step 1: EL1_SYSREGS
    have hStep1 : (do
        let i ← fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS
        let i1 ← lift (mask &&& i)
        if i1 != 0#u64 then do
          let s2 ← vcpu.copy_reg_range_to_frame st s vc frame 0#u64 fl4_abi.consts.vcpu_reg.CSSELR_EL1
          vcpu.copy_reg_range_to_frame st s2 vc frame fl4_abi.consts.vcpu_reg.ACTLR_EL1 fl4_abi.consts.vcpu_reg.MDCCINT_EL1
        else ok s) ⦃ s1 =>
        ∃ σ1, (NonDet.when (mask.bv &&& smEl1 ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange 0 vrCsselr)
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrActlr vrMdccint)) σ = ({((), σ1)}, False) ∧
          ReadInvA (L := L) s σ frame Bf s1 σ1 ⦄ := by
      rw [sm_el1_okR, bind_ok, lift_ok, bind_ok]
      by_cases h1 : (mask &&& 1#u64 != 0#u64) = true
      · have h1b : mask.bv &&& smEl1 ≠ 0 := fun e => by
          have : mask &&& 1#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h1
        rw [if_pos h1]
        have hcs : fl4_abi.consts.vcpu_reg.CSSELR_EL1.val = vrCsselr := by unfold fl4_abi.consts.vcpu_reg.CSSELR_EL1 vrCsselr; rfl
        have hact : fl4_abi.consts.vcpu_reg.ACTLR_EL1.val = vrActlr := by unfold fl4_abi.consts.vcpu_reg.ACTLR_EL1 vrActlr; rfl
        have hmdc : fl4_abi.consts.vcpu_reg.MDCCINT_EL1.val = vrMdccint := by unfold fl4_abi.consts.vcpu_reg.MDCCINT_EL1 vrMdccint; rfl
        refine WP.spec_bind (copy_reg_range_invA I0 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
          (by rw [hcs]; unfold vrCsselr; decide) (by rw [hcs]; unfold vrCsselr; decide)) ?_
        rintro s2 ⟨σ2, hsp2, I2⟩
        refine WP.spec_mono (copy_reg_range_invA I2 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
          (by rw [hact, hmdc]; unfold vrActlr vrMdccint; decide) (by rw [hmdc]; unfold vrMdccint; decide)) ?_
        rintro s1 ⟨σ1, hsp1, I1⟩
        refine ⟨σ1, ?_, I1⟩
        unfold NonDet.when; rw [if_pos h1b]
        rw [show (0#u64 : U64).val = 0 from rfl, hcs] at hsp2; rw [hact, hmdc] at hsp1
        rw [nd_bind_oneSc hsp2]; exact hsp1
      · have h1b : ¬ (mask.bv &&& smEl1 ≠ 0) := fun hne => h1 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h1, WP.spec_ok]
        exact ⟨σ, by unfold NonDet.when; rw [if_neg h1b]; rfl, I0⟩
    rw [sm_el1_okR, bind_ok, lift_ok, bind_ok] at hStep1 ⊢
    refine WP.spec_bind hStep1 ?_
    rintro s1 ⟨σ1, hsp1, I1⟩
    -- Step 2: HYP
    have hStep2 : (do
        let i2 ← fl4_abi.consts.vcpu_state_mask.HYP
        let i3 ← lift (mask &&& i2)
        if i3 != 0#u64 then do
          let i4 ← fl4_abi.consts.vcpu_reg.VMPIDR_EL2 * 8#u64
          let i5 ← lift (wa frame i4)
          let i6 ← vcpu.reg_get st s1 vc fl4_abi.consts.vcpu_reg.VMPIDR_EL2
          let s3 ← st.write s1 i5 i6
          let i7 ← fl4_abi.consts.vcpu_reg.VDISR_EL2 * 8#u64
          let i8 ← lift (wa frame i7)
          let i9 ← vcpu.reg_get st s3 vc fl4_abi.consts.vcpu_reg.VDISR_EL2
          let s4 ← st.write s3 i8 i9
          let s5 ← vcpu.copy_reg_range_to_frame st s4 vc frame fl4_abi.consts.vcpu_reg.VPIDR_EL2 fl4_abi.consts.vcpu_reg.VSESR_EL2
          vcpu.copy_reg_range_to_frame st s5 vc frame fl4_abi.consts.vcpu_reg.FAR_EL2 fl4_abi.consts.vcpu_reg.ESR_EL2
        else ok s1) ⦃ s2 =>
        ∃ σ2, (NonDet.when (mask.bv &&& smHyp ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) [vrVmpidr, vrVdisr]
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrVpidr vrVsesr)
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrFarEl2 vrEsrEl2)) σ1 = ({((), σ2)}, False) ∧
          ReadInvA (L := L) s σ frame Bf s2 σ2 ⦄ := by
      rw [sm_hyp_okR, bind_ok, lift_ok, bind_ok]
      by_cases h2 : (mask &&& 2#u64 != 0#u64) = true
      · have h2b : mask.bv &&& smHyp ≠ 0 := fun e => by
          have : mask &&& 2#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h2
        rw [if_pos h2]
        have hvmp : fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val = vrVmpidr := by unfold fl4_abi.consts.vcpu_reg.VMPIDR_EL2 vrVmpidr; rfl
        have hvdi : fl4_abi.consts.vcpu_reg.VDISR_EL2.val = vrVdisr := by unfold fl4_abi.consts.vcpu_reg.VDISR_EL2 vrVdisr; rfl
        have hvpi : fl4_abi.consts.vcpu_reg.VPIDR_EL2.val = vrVpidr := by unfold fl4_abi.consts.vcpu_reg.VPIDR_EL2 vrVpidr; rfl
        have hvse : fl4_abi.consts.vcpu_reg.VSESR_EL2.val = vrVsesr := by unfold fl4_abi.consts.vcpu_reg.VSESR_EL2 vrVsesr; rfl
        have hfar : fl4_abi.consts.vcpu_reg.FAR_EL2.val = vrFarEl2 := by unfold fl4_abi.consts.vcpu_reg.FAR_EL2 vrFarEl2; rfl
        have hesr : fl4_abi.consts.vcpu_reg.ESR_EL2.val = vrEsrEl2 := by unfold fl4_abi.consts.vcpu_reg.ESR_EL2 vrEsrEl2; rfl
        rw [u64_mul_okR (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqR s1 vc _ (by rw [hvmp]; unfold vrVmpidr; decide), bind_ok, L.write_eq, bind_ok]
        have hm1 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VMPIDR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩ := by congr 1; rw [hvmp]; unfold vrVmpidr; rfl
        rw [hm1, hvmp]
        obtain ⟨hst_vmp, Is3⟩ := I1.step hfit hal hBfAl hBfSpec huf (k := vrVmpidr) (by unfold vrVmpidr; decide)
          (L.mem s1 (vcpuRegWA vc vrVmpidr))
        set s3 := L.wr s1 (wa frame ⟨BitVec.ofNat 64 (8 * vrVmpidr)⟩) (L.mem s1 (vcpuRegWA vc vrVmpidr))
        set σs3 := setUm σ1 (storeMem σ1.machineState.underlyingMemory (bufAddr (specPtr frame) vrVmpidr)
          (L.mem s1 (vcpuRegWA vc vrVmpidr)).bv)
        rw [u64_mul_okR (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqR s3 vc _ (by rw [hvdi]; unfold vrVdisr; decide), bind_ok, L.write_eq, bind_ok]
        have hm2 : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VDISR_EL2.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVdisr)⟩ := by congr 1; rw [hvdi]; unfold vrVdisr; rfl
        rw [hm2, hvdi]
        obtain ⟨hst_vdi, Is4⟩ := Is3.step hfit hal hBfAl hBfSpec huf (k := vrVdisr) (by unfold vrVdisr; decide)
          (L.mem s3 (vcpuRegWA vc vrVdisr))
        have hkv1 : σ1.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [I1.kheap]; exact hkv
        have hkv3 : σs3.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [Is3.kheap]; exact hkv
        have hreg_vmp : (L.mem s1 (vcpuRegWA vc vrVmpidr)).bv = fl4VcpuRegGet xv vrVmpidr := by
          rw [I1.wr.mem_eq (hVcOff _ (by unfold vrVmpidr; decide)).1 (hVcOff _ (by unfold vrVmpidr; decide)).2]
          exact hSnap0 _ (by unfold vrVmpidr; decide)
        have hreg_vdi : (L.mem s3 (vcpuRegWA vc vrVdisr)).bv = fl4VcpuRegGet xv vrVdisr := by
          rw [Is3.wr.mem_eq (hVcOff _ (by unfold vrVdisr; decide)).1 (hVcOff _ (by unfold vrVdisr; decide)).2]
          exact hSnap0 _ (by unfold vrVdisr; decide)
        have hpair_spec : copyRegsToFrame (specPtr vc) (specPtr frame) [vrVmpidr, vrVdisr] σ1 =
            ({((), setUm σs3 (storeMem σs3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVdisr)
              (L.mem s3 (vcpuRegWA vc vrVdisr)).bv))}, False) := by
          rw [copyRegsToFrame_consR _ _ vrVmpidr [vrVdisr] hkv1
                (frame_bufAddr_al3A hfit hal (by unfold vrVmpidr; decide))
                (inUserFrame_of_kheapR I1.kheap (huf vrVmpidr (by unfold vrVmpidr; decide))), ← hreg_vmp,
              copyRegsToFrame_consR _ _ vrVdisr [] hkv3
                (frame_bufAddr_al3A hfit hal (by unfold vrVdisr; decide))
                (inUserFrame_of_kheapR Is3.kheap (huf vrVdisr (by unfold vrVdisr; decide))), ← hreg_vdi]
          simp [copyRegsToFrame, NonDet.mapMx]; rfl
        refine WP.spec_bind (copy_reg_range_invA Is4 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
          (by rw [hvpi, hvse]; unfold vrVpidr vrVsesr; decide) (by rw [hvse]; unfold vrVsesr; decide)) ?_
        rintro s5 ⟨σ5, hsp5, I5⟩
        refine WP.spec_mono (copy_reg_range_invA I5 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
          (by rw [hfar, hesr]; unfold vrFarEl2 vrEsrEl2; decide) (by rw [hesr]; unfold vrEsrEl2; decide)) ?_
        rintro s2 ⟨σ2, hsp2, I2⟩
        refine ⟨σ2, ?_, I2⟩
        unfold NonDet.when; rw [if_pos h2b, nd_bind_oneSc hpair_spec]
        rw [hvpi, hvse] at hsp5; rw [hfar, hesr] at hsp2
        rw [nd_bind_oneSc hsp5]; exact hsp2
      · have h2b : ¬ (mask.bv &&& smHyp ≠ 0) := fun hne => h2 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h2, WP.spec_ok]
        exact ⟨σ1, by unfold NonDet.when; rw [if_neg h2b]; rfl, I1⟩
    rw [sm_hyp_okR, bind_ok, lift_ok, bind_ok] at hStep2 ⊢
    refine WP.spec_bind hStep2 ?_
    rintro s2 ⟨σ2, hsp2, I2⟩
    -- Step 3: TIMER
    have hStep3 : (do
        let i4 ← fl4_abi.consts.vcpu_state_mask.TIMER
        let i5 ← lift (mask &&& i4)
        if i5 != 0#u64 then do
          let s4 ← vcpu.copy_reg_range_to_frame st s2 vc frame fl4_abi.consts.vcpu_reg.CNTV_CTL fl4_abi.consts.vcpu_reg.CNTKCTL_EL1
          let i6 ← 64#u64 + 37#u64
          let i7 ← i6 * 8#u64
          let vppi_addr ← lift (wa frame i7)
          let i8 ← lift (wa vc vcpu.VPPI_MASKED)
          let i9 ← st.read s4 i8
          st.write s4 vppi_addr i9
        else ok s2) ⦃ s3 =>
        ∃ σ3, (NonDet.when (mask.bv &&& smTimer ≠ 0) do
            copyRegsToFrame (specPtr vc) (specPtr frame) (idxRange vrCntvCtl vrCntkctl)
            let v ← getVcpu (specPtr vc)
            storeWordOffs (specPtr frame) vppiWord (if v.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0)) σ2 = ({((), σ3)}, False) ∧
          ReadInvA (L := L) s σ frame Bf s3 σ3 ⦄ := by
      rw [sm_timer_okR, bind_ok, lift_ok, bind_ok]
      by_cases h3 : (mask &&& 4#u64 != 0#u64) = true
      · have h3b : mask.bv &&& smTimer ≠ 0 := fun e => by
          have : mask &&& 4#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h3
        rw [if_pos h3]
        have hctl : fl4_abi.consts.vcpu_reg.CNTV_CTL.val = vrCntvCtl := by unfold fl4_abi.consts.vcpu_reg.CNTV_CTL vrCntvCtl; rfl
        have hkctl : fl4_abi.consts.vcpu_reg.CNTKCTL_EL1.val = vrCntkctl := by unfold fl4_abi.consts.vcpu_reg.CNTKCTL_EL1 vrCntkctl; rfl
        refine WP.spec_bind (copy_reg_range_invA I2 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
          (by rw [hctl, hkctl]; unfold vrCntvCtl vrCntkctl; decide) (by rw [hkctl]; unfold vrCntkctl; decide)) ?_
        rintro s4 ⟨σ4, hsp4, I4⟩
        rw [u64_add_ok (by decide), bind_ok, u64_mul_okR (by decide), bind_ok, lift_ok, bind_ok,
            lift_ok, bind_ok, L.read_eq, bind_ok, L.write_eq, WP.spec_ok]
        have hvppi_off : wa vc vcpu.VPPI_MASKED = wa vc 16#u64 := by unfold vcpu.VPPI_MASKED; rfl
        rw [hvppi_off]
        have hvppi_eq : L.mem s4 (wa vc 16#u64) = L.mem s (wa vc 16#u64) :=
          I4.wr.mem_eq (hVcHdrOff 16#u64 (by change 16 < 4096; omega) (by change 16 % 8 = 0; omega)).1
                       (hVcHdrOff 16#u64 (by change 16 < 4096; omega) (by change 16 % 8 = 0; omega)).2
        have hvppi_bv : (L.mem s4 (wa vc 16#u64)).bv = if xv.vcpuVppiMasked .vppiEventIRQ_VTimer then 1 else 0 := by
          rw [hvppi_eq]
          have h := (R6.snap.snap vc hvc xv hkv).2.1
          cases hv : xv.vcpuVppiMasked .vppiEventIRQ_VTimer <;> simp [hv] at h ⊢ <;> rw [h] <;> rfl
        have hkv4 : σ4.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [I4.kheap]; exact hkv
        have hvp_mul : (⟨BitVec.ofNat 64 ((⟨BitVec.ofNat 64 (64#u64.val + 37#u64.val)⟩ : U64).val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vppiWord)⟩ := rfl
        rw [hvp_mul]
        obtain ⟨hst_vp, I3⟩ := I4.step hfit hal hBfAl hBfSpec huf (k := vppiWord) (by unfold vppiWord; decide)
          (L.mem s4 (wa vc 16#u64))
        refine ⟨_, ?_, I3⟩
        unfold NonDet.when; rw [if_pos h3b]
        rw [hctl, hkctl] at hsp4
        rw [nd_bind_oneSc hsp4, nd_bind_oneSc (getVcpu_eqA hkv4), ← hvppi_bv]; exact hst_vp
      · have h3b : ¬ (mask.bv &&& smTimer ≠ 0) := fun hne => h3 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h3, WP.spec_ok]
        exact ⟨σ2, by unfold NonDet.when; rw [if_neg h3b]; rfl, I2⟩
    rw [sm_timer_okR, bind_ok, lift_ok, bind_ok] at hStep3 ⊢
    refine WP.spec_bind hStep3 ?_
    rintro s3 ⟨σ3, hsp3, I3⟩
    -- Step 4: VGIC / VGIC_LR / GPRS
    rw [sm_vgic_okR, bind_ok, lift_ok, bind_ok]
    by_cases h4 : (mask &&& 8#u64 != 0#u64) = true
    · have h4b : mask.bv &&& smVgic ≠ 0 := fun e => by
        have : mask &&& 8#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h4
      rw [if_pos h4, vcpu_num_lrs_eqA hP a, bind_ok]
      obtain ⟨g, hga, hgb⟩ := hP.gic a
      rw [hga, bind_ok]
      have hgvtr : fl4_abi.consts.vcpu_reg.VGIC_VTR.val = vrVgicVtr := by unfold fl4_abi.consts.vcpu_reg.VGIC_VTR vrVgicVtr; rfl
      have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
      have hap03 : fl4_abi.consts.vcpu_reg.VGIC_AP0R3.val = vrVgicAp0r3 := by unfold fl4_abi.consts.vcpu_reg.VGIC_AP0R3 vrVgicAp0r3; rfl
      have hdec : (decide (g = 3#u64)) = fl4GicV3 := hgb
      rw [u64_mul_okR (by rw [hgvtr]; unfold vrVgicVtr; decide), bind_ok, lift_ok, bind_ok,
          hP.vtr a, bind_ok, hdec, vcpu_abi_vgic_vtr_eqA hP a, bind_ok, L.write_eq, bind_ok]
      have hm_vtr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_VTR.val * 8#u64.val)⟩ : U64) =
          ⟨BitVec.ofNat 64 (8 * vrVgicVtr)⟩ := by congr 1; rw [hgvtr]; unfold vrVgicVtr; rfl
      rw [hm_vtr]
      obtain ⟨hst_vtr, Is4⟩ := I3.step hfit hal hBfAl hBfSpec huf (k := vrVgicVtr) (by unfold vrVgicVtr; decide) ⟨abiVgicVtr⟩
      refine WP.spec_bind (copy_reg_range_invA Is4 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff
        (by rw [hvhcr, hap03]; unfold vrVgicHcr vrVgicAp0r3; decide) (by rw [hap03]; unfold vrVgicAp0r3; decide)) ?_
      rintro s5 ⟨σ5, hsp5, I5⟩
      refine WP.spec_bind (read_ap1r_loop_invA I5 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff) ?_
      rintro s6 ⟨σ6, hsp6, I6⟩
      refine WP.spec_bind (read_lrs_loop_invA I6 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff) ?_
      rintro s7 ⟨σ7, hsp7, I7⟩
      refine WP.spec_mono (hGprs_step s7 σ7 I7) ?_
      rintro s' ⟨σ', hsp', I'⟩
      refine ⟨σ', ?_, I'⟩
      unfold fl4ReadStateToFrame
      rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_pos h4b, nd_bind_oneSc hst_vtr]
      rw [hvhcr, hap03] at hsp5
      rw [nd_bind_oneSc hsp5, nd_bind_oneSc hsp6, nd_bind_oneSc hsp7]; exact hsp'
    · have h4b : ¬ (mask.bv &&& smVgic ≠ 0) := fun hne => h4 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
      rw [if_neg h4, sm_vgic_lr_okR, bind_ok, lift_ok, bind_ok]
      by_cases h5 : (mask &&& 32#u64 != 0#u64) = true
      · have h5b : mask.bv &&& smVgicLr ≠ 0 := fun e => by
          have : mask &&& 32#u64 = 0#u64 := u64_eq_of_bv_eq e; simp [this] at h5
        rw [if_pos h5, vcpu_num_lrs_eqA hP a, bind_ok]
        have hvhcr : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
        have helrsr : fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val = vrVgicElrsr := by unfold fl4_abi.consts.vcpu_reg.VGIC_ELRSR vrVgicElrsr; rfl
        rw [u64_mul_okR (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqR s3 vc _ (by rw [hvhcr]; unfold vrVgicHcr; decide), bind_ok, L.write_eq, bind_ok]
        have hm_hcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_HCR.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩ := by congr 1; rw [hvhcr]; unfold vrVgicHcr; rfl
        rw [hm_hcr, hvhcr]
        obtain ⟨hst_hcr, Is4⟩ := I3.step hfit hal hBfAl hBfSpec huf (k := vrVgicHcr) (by unfold vrVgicHcr; decide)
          (L.mem s3 (vcpuRegWA vc vrVgicHcr))
        set s4 := L.wr s3 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩) (L.mem s3 (vcpuRegWA vc vrVgicHcr))
        set σs4 := setUm σ3 (storeMem σ3.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)
          (L.mem s3 (vcpuRegWA vc vrVgicHcr)).bv)
        rw [u64_mul_okR (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, lift_ok, bind_ok,
            vcpu_reg_get_u64_eqR s4 vc _ (by rw [helrsr]; unfold vrVgicElrsr; decide), bind_ok, L.write_eq, bind_ok]
        have hm_elr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_ELRSR.val * 8#u64.val)⟩ : U64) =
            ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩ := by congr 1; rw [helrsr]; unfold vrVgicElrsr; rfl
        rw [hm_elr, helrsr]
        obtain ⟨hst_elr, Is5⟩ := Is4.step hfit hal hBfAl hBfSpec huf (k := vrVgicElrsr) (by unfold vrVgicElrsr; decide)
          (L.mem s4 (vcpuRegWA vc vrVgicElrsr))
        have hkv3 : σ3.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [I3.kheap]; exact hkv
        have hkv4 : σs4.kheap (specPtr vc) = some (.archObj (.vcpu xv)) := by rw [Is4.kheap]; exact hkv
        have hreg_hcr : (L.mem s3 (vcpuRegWA vc vrVgicHcr)).bv = fl4VcpuRegGet xv vrVgicHcr := by
          rw [I3.wr.mem_eq (hVcOff _ (by unfold vrVgicHcr; decide)).1 (hVcOff _ (by unfold vrVgicHcr; decide)).2]
          exact hSnap0 _ (by unfold vrVgicHcr; decide)
        have hreg_elr : (L.mem s4 (vcpuRegWA vc vrVgicElrsr)).bv = fl4VcpuRegGet xv vrVgicElrsr := by
          rw [Is4.wr.mem_eq (hVcOff _ (by unfold vrVgicElrsr; decide)).1 (hVcOff _ (by unfold vrVgicElrsr; decide)).2]
          exact hSnap0 _ (by unfold vrVgicElrsr; decide)
        have hpair_spec : copyRegsToFrame (specPtr vc) (specPtr frame) [vrVgicHcr, vrVgicElrsr] σ3 =
            ({((), setUm σs4 (storeMem σs4.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicElrsr)
              (L.mem s4 (vcpuRegWA vc vrVgicElrsr)).bv))}, False) := by
          rw [copyRegsToFrame_consR _ _ vrVgicHcr [vrVgicElrsr] hkv3
                (frame_bufAddr_al3A hfit hal (by unfold vrVgicHcr; decide))
                (inUserFrame_of_kheapR I3.kheap (huf vrVgicHcr (by unfold vrVgicHcr; decide))), ← hreg_hcr,
              copyRegsToFrame_consR _ _ vrVgicElrsr [] hkv4
                (frame_bufAddr_al3A hfit hal (by unfold vrVgicElrsr; decide))
                (inUserFrame_of_kheapR Is4.kheap (huf vrVgicElrsr (by unfold vrVgicElrsr; decide))), ← hreg_elr]
          simp [copyRegsToFrame, NonDet.mapMx]; rfl
        have hloop3 : vcpu.read_state_to_frame_loop3 st (L.wr s4 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩)
            (L.mem s4 (vcpuRegWA vc vrVgicElrsr))) vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 =
            vcpu.read_state_to_frame_loop1 st (L.wr s4 (wa frame ⟨BitVec.ofNat 64 (8 * vrVgicElrsr)⟩)
            (L.mem s4 (vcpuRegWA vc vrVgicElrsr))) vc frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ 0#u64 := by
          unfold vcpu.read_state_to_frame_loop3 vcpu.read_state_to_frame_loop1; congr 1
        rw [hloop3]
        refine WP.spec_bind (read_lrs_loop_invA Is5 hfit hal hBfAl hBfSpec huf hkv hSnap0 hVcOff) ?_
        rintro s6 ⟨σ6, hsp6, I6⟩
        refine WP.spec_mono (hGprs_step s6 σ6 I6) ?_
        rintro s' ⟨σ', hsp', I'⟩
        refine ⟨σ', ?_, I'⟩
        unfold fl4ReadStateToFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_pos h5b, nd_bind_oneSc hpair_spec]; exact hsp6)]
        exact hsp'
      · have h5b : ¬ (mask.bv &&& smVgicLr ≠ 0) := fun hne => h5 (bne_iff_ne.2 (fun e => hne (congrArg UScalar.bv e)))
        rw [if_neg h5]
        refine WP.spec_mono (hGprs_step s3 σ3 I3) ?_
        rintro s' ⟨σ', hsp', I'⟩
        refine ⟨σ', ?_, I'⟩
        unfold fl4ReadStateToFrame
        rw [nd_bind_oneSc hsp1, nd_bind_oneSc hsp2, nd_bind_oneSc hsp3, if_neg h4b]
        rw [nd_bind_oneSc (by unfold NonDet.when; rw [if_neg h5b]; rfl)]
        exact hsp'

/-- **`vcpu.read_state_to_frame` refinement on `JStage3TA`**: when `frame = wa ptr offset`
lies inside a non-device `VM_READ_WRITE` frame cap in `OS` with `offset % 64 = 0` and
`offset + 1024 ≤ 2 ^ bits`, `vcpu.read_state_to_frame` refines `fl4ReadStateToFrame` and
preserves `JStage3TA`, `SchedValidA`, `VcpuRec6A`, `Clock`, spec time, `OSKeep`,
`WritesIn ... (VcpuWrNoStA ...)`, and `VcpuSpecStepA`. -/
theorem vcpu_read_state_to_frame_stage3TA
    {AR : A → HwRootA → Prop} {Clock : A → Fl4SpecA64.MachineState → Prop}
    {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J7 : JSlotA S}
    [J7PpA st J7] [J7PpKA st J7] [J7FrA st J7]
    {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hSV : SchedValidA σ)
    (R6 : VcpuRec6A st Z OS Bf s σ)
    (hCl : Clock a σ.machineState)
    (hClFr : ∀ a' ms ms', Clock a' ms → ms'.timeState = ms.timeState →
      ms'.lastMachineTime = ms.lastMachineTime → Clock a' ms')
    (hP : VcpuPlatAgreeA ar)
    {vc : U64} (hvc : vc ∈ Z.V)
    {y ptr : U64} {sz : capability.FrameSize} {mp ept : Bool} {asid va bits offset : U64}
    (hy : y ∈ OS)
    (hcap : capA st s y = .Frame ptr sz capability.VM_READ_WRITE false mp ept asid va)
    (hbits : capability.FrameSize.bits sz = ok bits)
    (hoff64 : offset &&& 63#u64 = 0#u64)
    (hoff_lt : offset.val < 2 ^ bits.val)
    (hoff_sz : 2 ^ bits.val - offset.val ≥ 1024)
    (mask : U64) :
    let frame := wa ptr offset
    vcpu.read_state_to_frame st ar s a vc frame mask ⦃ s' =>
      ∃ σ' : Fl4SpecA64.State Unit,
        fl4ReadStateToFrame (specPtr vc) (specPtr frame) mask.bv σ = ({((), σ')}, False) ∧
        JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s' a σ' m ∧
        SchedValidA σ' ∧
        VcpuRec6A st Z OS Bf s' σ' ∧
        Clock a σ'.machineState ∧
        σ'.machineState.timeState = σ.machineState.timeState ∧
        σ'.machineState.lastMachineTime = σ.machineState.lastMachineTime ∧
        σ'.kheap = σ.kheap ∧
        L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
        OSKeep st OS s s' ∧
        WritesIn st s s' (VcpuWrNoStA st Z OS s) ∧
        VcpuSpecStepA H σ σ' ∧
        (∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o)) ∧
        (∀ u ∈ Z.T, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa u o) = L.mem s (wa u o)) ∧
        FrKeepA st OS s σ s' σ' ⦄ := by
  refine WP.spec_mono (vcpu_read_state_to_frame_coreA J.toVcpuCoreA hSV R6 hCl hClFr hP hvc hy hcap hbits hoff64 hoff_lt hoff_sz mask) ?_
  rintro s' ⟨σ', hsp, J', hSV', R6', hCl', hts, hlm, hkh, hksb, hcpu, osk, hw, hHS, hvcE, htcbE, fk⟩
  exact ⟨σ', hsp, J'.toTA (J.sact.of_vcpuStepA hHS), hSV', R6', hCl', hts, hlm, hkh, hksb, hcpu, osk, hw, hHS, hvcE, htcbE, fk⟩

end read_stage3

end
end Fl4ProofsA64.P3.Vcpu
