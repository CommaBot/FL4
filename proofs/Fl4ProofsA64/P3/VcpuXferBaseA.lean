/-
P3 (aarch64, A64-P3 S4 W3): **VCPU state-transfer refinement** (`vcpu.read_vgic_frame`,
`vcpu.copy_reg_range_to_frame`, `vcpu.read_state_to_frame`, `vcpu.copy_reg_range_from_frame`,
`vcpu.write_state_from_frame`, and labels 67 `ARMVCPUReadState` / 68 `ARMVCPUWriteState` on
`VcpuTopPostA`).

No new named premise.
-/
import Fl4ProofsA64.P3.VcpuRegJA
import Fl4ProofsA64.P3.FrontEndExtraA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Local helpers & state-transfer bundle -/

theorem lift_ok {α : Type} (x : α) : (lift x : Result α) = ok x := rfl

theorem u64_mul_ok {x y : U64} (h : x.val * y.val < 2 ^ 64) :
    x * y = ok ⟨BitVec.ofNat 64 (x.val * y.val)⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.mul_spec (x := x) (y := y)
    (by simp [U64.max, U64.numBits, UScalar.size, UScalarTy.numBits]; omega)) ?_
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr]
  change x.val * y.val = (BitVec.ofNat 64 (x.val * y.val)).toNat
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt h).symm

theorem u64_sub_ok {x y : U64} (hle : y.val ≤ x.val) :
    x - y = ok ⟨BitVec.ofNat 64 (x.val - y.val)⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.sub_spec (x := x) (y := y) hle) ?_
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr.1]
  change x.val - y.val = (BitVec.ofNat 64 (x.val - y.val)).toNat
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have := x.hBounds; simp [U64.numBits, UScalar.size, UScalarTy.numBits] at this; omega)).symm

theorem u64_shl_u64_ok {x y : U64} (hy : y.val < 64) :
    x <<< y = ok ⟨x.bv <<< y.val⟩ :=
  u64_shl_ok hy

theorem spec_bind_assoc {α β γ : Type} {x : Result α} {f : α → Result β} {g : β → Result γ}
    {P : β → Prop} {Q : γ → Prop}
    (h1 : (do let a ← x; f a) ⦃ P ⦄)
    (h2 : ∀ b, P b → g b ⦃ Q ⦄) :
    (do let a ← x; let b ← f a; g b) ⦃ Q ⦄ := by
  rw [← Std.bind_assoc]; exact WP.spec_bind h1 h2

theorem ndE_throw_bind {α β : Type} (e : SyscallError) (f : α → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.throwError e >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.throwError
  change ((NonDet.pure (Except.error e)) >>= (ExceptT.bindCont f)) σ = _
  rw [nd_bind_oneSc (m := NonDet.pure (Except.error e)) rfl]; rfl

theorem ndE_whenE_true {β : Type} {P : Prop} [Decidable P] (h : P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f).run σ = ({(.error e, σ)}, False) := by
  unfold NonDetE.whenE; rw [if_pos h]; exact ndE_throw_bind e f σ

theorem ndE_whenE_false {β : Type} {P : Prop} [Decidable P] (h : ¬ P)
    (e : SyscallError) (f : Unit → SEMonad Unit β) (σ : State Unit) :
    (NonDetE.whenE P (NonDetE.throwError e) >>= f).run σ = (f ()).run σ := by
  unfold NonDetE.whenE; rw [if_neg h]
  change ((NonDet.pure (Except.ok ())) >>= (ExceptT.bindCont f)) σ = _
  rw [nd_bind_oneSc (m := NonDet.pure (Except.ok ())) rfl]; rfl

theorem ndE_liftE_bind {α β : Type} (m : SMonad Unit α) (f : α → SEMonad Unit β)
    (σ σ' : State Unit) (a : α) (hm : m σ = ({(a, σ')}, False)) :
    (NonDetE.liftE m >>= f).run σ = (f a).run σ' := by
  have h1 : (NonDetE.liftE (ε := SyscallError) m).run σ = ({(Except.ok a, σ')}, False) := by
    change (m >>= fun x => NonDet.pure (Except.ok x)) σ = _
    rw [nd_bind_oneSc hm]; rfl
  change (ExceptT.run (NonDetE.liftE (ε := SyscallError) m) >>= ExceptT.bindCont f) σ = _
  rw [nd_bind_oneSc h1]; rfl

theorem doMachineOp_oneSc {α : Type} {mop : NonDet MachineState α} {σ : State Unit}
    {r : α} {ms' : MachineState} (hm : mop σ.machineState = ({(r, ms')}, False)) :
    doMachineOp mop σ = ({(r, { σ with machineState := ms' })}, False) := by
  unfold doMachineOp
  rw [nd_bind_oneSc (m := NonDet.gets (fun s : State Unit => s.machineState)) rfl]
  have hsel : NonDet.selectF (mop σ.machineState) σ = ({((r, ms'), σ)}, False) := by
    rw [hm]; unfold NonDet.selectF
    exact Prod.ext (by ext ⟨x1, x2⟩; simp) rfl
  rw [nd_bind_oneSc hsel]
  dsimp only
  rw [nd_bind_oneSc (m := NonDet.modify (fun state : State Unit => { state with machineState := ms' })) rfl]
  rfl

theorem al3_of_aligned_bufAddr {frame : U64} {k : Nat}
    (hfit : frame.val + 8 * k < 2 ^ 64)
    (hal : Aligned (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)) :
    bufAddr (specPtr frame) k &&& mask 3 = 0 := by
  rw [← specPtr_wa_wordA hfit]
  apply BitVec.eq_of_toNat_eq
  have hmod : (specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).toNat % 8 = 0 := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, specPtr_mod _ (by omega)]; exact hal
  have hm3 : (mask 3 : Word).toNat = 7 := by unfold mask; decide
  rw [BitVec.toNat_and, hm3]
  change (specPtr (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).toNat &&& (2 ^ 3 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact hmod

theorem loadWordOffs_eqA (frame : ObjRef) (k : Nat) (σ : State Unit)
    (hal : bufAddr frame k &&& mask 3 = 0) :
    loadWordOffs (Z := Unit) frame k σ =
      ({(loadWordAt σ.machineState.underlyingMemory (bufAddr frame k), σ)}, False) := by
  unfold loadWordOffs
  have hlw : loadWord (bufAddr frame k) σ.machineState =
      ({(loadWordAt σ.machineState.underlyingMemory (bufAddr frame k), σ.machineState)}, False) := by
    unfold loadWord
    rw [nd_bind_oneSc (m := NonDet.gets MachineState.underlyingMemory) rfl]
    have ha : NonDet.assert (bufAddr frame k &&& mask 3 = 0) σ.machineState = ({((), σ.machineState)}, False) := by
      unfold NonDet.assert; exact Prod.ext (by ext x; simp [hal]) (by simp [hal])
    rw [nd_bind_oneSc ha]; rfl
  rw [show frame + BitVec.ofNat 64 (k * wordSize) = bufAddr frame k from rfl, doMachineOp_oneSc hlw]

theorem storeWordOffs_eqA (frame : ObjRef) (k : Nat) (w : Word) (σ : State Unit)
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
  rw [doMachineOp_oneSc hsw]; rfl

theorem mapMx_appendA {α : Type} (f : α → SMonad Unit Unit) (xs ys : List α) (σ : State Unit) :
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

theorem wm_valP (a b : U64) :
    (core.num.U64.wrapping_mul a b).val = a.val * b.val % 2 ^ 64 := by
  simp only [core.num.U64.wrapping_mul_val_eq, U64.numBits, UScalar.size, UScalarTy.numBits]

theorem nodeAt_wrA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) (b w c o : U64) : L.nodeAt (L.wr s b w) c o = L.nodeAt s c o :=
  nodeAt_of_ksb (L.ksb_wr s b w) c o

theorem nodeAt_eq_wa_ksbA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) (c o : U64) (hc : c.val < 128) (ho : o.val < 4288) :
    ∃ k : U64, k.val < ksSizeA ∧ L.nodeAt s c o = wa (L.ksb s) k := by
  have hm : (core.num.U64.wrapping_mul c 4288#u64).val = c.val * 4288 := by
    rw [wm_valP]; change c.val * 4288 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have ha1 : (wa 223488#u64 (core.num.U64.wrapping_mul c 4288#u64)).val = 223488 + c.val * 4288 := by
    rw [wa_valP, hm]; change (223488 + c.val * 4288) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have ha2 : (wa (wa 223488#u64 (core.num.U64.wrapping_mul c 4288#u64)) o).val = 223488 + c.val * 4288 + o.val := by
    rw [wa_valP, ha1]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨wa (wa 223488#u64 (core.num.U64.wrapping_mul c 4288#u64)) o, by rw [ha2]; unfold ksSizeA; omega, ?_⟩
  apply u64_eq_of_bv_eq
  have hwa_bv : ∀ x y : U64, (wa x y).bv = x.bv + y.bv := fun x y => by
    apply BitVec.eq_of_toNat_eq; change (wa x y).val = (x.bv + y.bv).toNat
    rw [wa_valP, BitVec.toNat_add]; rfl
  unfold LawfulStore.nodeAt
  simp only [hwa_bv, BitVec.add_assoc]

theorem FootA_of_ksb_cpu_impA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (Z : XSetsA) {s s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) {q : U64}
    (hf : FootA (L := L) Z s' q) : FootA (L := L) Z s q := by
  have h1 : ∀ c o, L.nodeAt s' c o = L.nodeAt s c o := fun c o => nodeAt_of_ksb hks c o
  cases hf with
  | slot y _ hy hw => exact FootA.slot y _ hy hw
  | nslot _ hn =>
    apply FootA.nslot
    cases hn with
    | node c _ hc ho => exact FootNA.node c _ hc (by simpa [h1] using ho)
    | cur _ ho => exact FootNA.cur _ (by simpa [h1, hcpu] using ho)
    | tcb t _ ht ho => exact FootNA.tcb t _ ht ho
    | sc c hc => exact FootNA.sc c hc
    | vcpu v _ hv ho => exact FootNA.vcpu v _ hv ho
    | irq i hi => exact (by simpa [hks] using FootNA.irq (L := L) (s := s) (Z := Z) i hi)
    | cur2 _ ho => exact FootNA.cur2 _ (by simpa [h1, hcpu] using ho)
    | glob _ ho => exact FootNA.glob _ (by simpa [hks] using ho)
    | tcb2 t _ ht ho => exact FootNA.tcb2 t _ ht ho
    | sc2 c hc => exact FootNA.sc2 c hc
    | vs _ h => exact FootNA.vs _ (by simpa [hks] using h)
    | ext _ h => exact FootNA.ext _ h

theorem FootA_of_ksb_cpuA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (Z : XSetsA) {s s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s) (q : U64) :
    FootA (L := L) Z s' q ↔ FootA (L := L) Z s q :=
  ⟨FootA_of_ksb_cpu_impA Z hks hcpu, FootA_of_ksb_cpu_impA Z hks.symm hcpu.symm⟩

theorem FootA_wr_eqA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (Z : XSetsA) (s : S) (b w : U64) (q : U64) :
    FootA (L := L) Z (L.wr s b w) q ↔ FootA (L := L) Z s q :=
  FootA_of_ksb_cpuA Z (L.ksb_wr s b w) (L.cpu_wr s b w) q

theorem sm_el1_ok : fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS = ok 1#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.EL1_SYSREGS.spec
theorem sm_hyp_ok : fl4_abi.consts.vcpu_state_mask.HYP = ok 2#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.HYP.spec
theorem sm_timer_ok : fl4_abi.consts.vcpu_state_mask.TIMER = ok 4#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.TIMER.spec
theorem sm_vgic_ok : fl4_abi.consts.vcpu_state_mask.VGIC = ok 8#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC.spec
theorem sm_gprs_ok : fl4_abi.consts.vcpu_state_mask.GPRS = ok 16#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.GPRS.spec
theorem sm_vgic_lr_ok : fl4_abi.consts.vcpu_state_mask.VGIC_LR = ok 32#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.VGIC_LR.spec
theorem sm_all_ok : fl4_abi.consts.vcpu_state_mask.ALL = ok 63#u64 :=
  eq_of_spec_fd Fl4ProofsA64.P0.Consts.fl4_abi.consts.vcpu_state_mask.ALL.spec

/-- `regs.sanitise_vcpu_spsr` equals `sanitiseVcpuSpsr`. -/
theorem sanitise_vcpu_spsr_eqA (v : U64) :
    regs.sanitise_vcpu_spsr v = ok ⟨sanitiseVcpuSpsr v.bv⟩ := by
  unfold regs.sanitise_vcpu_spsr sanitiseVcpuSpsr
  dsimp only
  rw [lift_ok, bind_ok]
  set m : U64 := v &&& 31#u64
  have hm : m.bv = v.bv &&& 0x1f := rfl
  have hall : regs.VCPU_PSTATE_ALLOWED =
      ok ⟨(0xf <<< 28) ||| (1 <<< 25) ||| (1 <<< 24) ||| (1 <<< 23) ||| (1 <<< 22) |||
          (1 <<< 21) ||| (1 <<< 20) ||| (1 <<< 12) ||| (3 <<< 10) ||| (0xf <<< 6)⟩ :=
    eq_of_spec_fd Fl4ProofsA64.P0.Consts.regs.VCPU_PSTATE_ALLOWED.spec
  by_cases h0 : m = 0#u64
  · have h0b : v.bv &&& 0x1f = 0 := by rw [← hm, h0]; rfl
    rw [if_pos h0, bind_ok, hall, bind_ok, lift_ok, bind_ok, if_pos (Or.inl h0b)]
    exact congrArg ok (u64_eq_of_bv_eq (by simp [m, h0b]))
  · rw [if_neg h0]
    have h0b : v.bv &&& 0x1f ≠ 0 := fun e => h0 (u64_eq_of_bv_eq e)
    by_cases h4 : m = 4#u64
    · have h4b : v.bv &&& 0x1f = 4 := by rw [← hm, h4]; rfl
      rw [if_pos h4, bind_ok, hall, bind_ok, lift_ok, bind_ok, if_pos (Or.inr (Or.inl h4b))]
      exact congrArg ok (u64_eq_of_bv_eq (by simp [m, h4b]))
    · rw [if_neg h4]
      have h4b : v.bv &&& 0x1f ≠ 4 := fun e => h4 (u64_eq_of_bv_eq e)
      by_cases h5 : m = 5#u64
      · have h5b : v.bv &&& 0x1f = 5 := by rw [← hm, h5]; rfl
        rw [if_pos h5, bind_ok, hall, bind_ok, lift_ok, bind_ok, if_pos (Or.inr (Or.inr h5b))]
        exact congrArg ok (u64_eq_of_bv_eq (by simp [m, h5b]))
      · have h5b : v.bv &&& 0x1f ≠ 5 := fun e => h5 (u64_eq_of_bv_eq e)
        rw [if_neg h5, bind_ok, hall, bind_ok, lift_ok, bind_ok,
            if_neg (by rintro (h | h | h); exact h0b h; exact h4b h; exact h5b h)]
        exact congrArg ok (u64_eq_of_bv_eq rfl)

/-- Every TCB in `T` has its 37 concrete user registers matching `tcb.tcbArch.tcbContext.userRegs`. -/
def TcbRegsRelA (mem : U64 → U64) (σ : State Unit) (T : Set U64) : Prop :=
  ∀ t ∈ T, ∀ x : Tcb, σ.kheap (specPtr t) = some (.tcb x) →
    ∀ r : Register, (mem (Endp.regA t (regIdxA r))).bv = x.tcbArch.tcbContext.userRegs r

/-- Static placement side-conditions for user frames `Ub` and TCB registers. -/
structure UbFootDisjA (Z : XSetsA) (OS Ub : Set U64) : Prop where
  al_os : ∀ y ∈ OS, Aligned y
  disj_slotW : ∀ b ∈ Ub, ∀ y, SlotWA Z.th y →
    b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64
  disj_vs : ∀ b ∈ Ub, ∀ ksb, ¬ VsFootA Z.Pp Z.S1 Z.Y ksb b
  disj_ext : ∀ b ∈ Ub, ¬ ExtFootE Z.X Z.Y Z.T2 b
  tcb_al : ∀ t ∈ Z.T, TcbAddr t
  tcb_offVs : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → ∀ ksb, ¬ VsFootA Z.Pp Z.S1 Z.Y ksb (wa t K)
  tcb_offExt : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 → ¬ ExtFootE Z.X Z.Y Z.T2 (wa t K)
  tcb_offOs : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
    ∀ y ∈ OS, wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64
  tcb_offKs : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
    ∀ ksb : U64, ¬ (ksb.val ≤ (wa t K).val ∧ (wa t K).val < ksb.val + ksSizeA) → True
  tcb_offSc : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
    ∀ c ∈ Z.C, ∀ o : U64, o.val < 4096 → wa t K ≠ wa c o

/-- The 128-word state-transfer window `[frame, frame + 1024)` lies inside `Ub` without wrap. -/
def FrameWinA (Ub : Set U64) (frame : U64) : Prop :=
  frame.val + 1024 ≤ 2 ^ 64 ∧
  ∀ k : Nat, k < 128 → wa frame ⟨BitVec.ofNat 64 (8 * k)⟩ ∈ Ub

/-- Joint state bundle preserved across every step of `read_state_to_frame` and `write_state_from_frame`. -/
structure VcpuXferStateA {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
    (AR : A → HwRootA → Prop) (Z : XSetsA) (OS Ub : Set U64)
    (m : Fl4SpecA64.McState) (a : A) (s : S) (σ : State Unit) : Prop where
  j : JAtZAX (L := L) AR Z s a σ m
  tr : TreeA st OS Z.G.chains Z.G.par s
  car : CarryA Z (L.mem s) σ
  vcpu : VcpuRelA (L := L) Z OS Ub s σ
  fmem : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory
  regs : TcbRegsRelA (L.mem s) σ Z.T

section xfer_frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem writesIn_wrA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    (s : S) (b w : U64) (hba : Aligned b) : WritesIn st s (L.wr s b w) (· = b) :=
  ⟨L.ksb_wr s b w, L.cpu_wr s b w, fun _ hqa hne => mem_wr_neA hba hqa (Ne.symm hne)⟩

/-- Every word `b ∈ Ub` misses `FootA Z s`. -/
theorem not_footA_of_ubA {Z : XSetsA} {OS Ub : Set U64} {s : S}
    (hV : VcPlacedA Z OS Ub (L.ksb s))
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) um)
    (hU : UbFootDisjA Z OS Ub)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    {b : U64} (hb : b ∈ Ub) : ¬ FootA (L := L) Z s b := by
  have hks : ∀ o : U64, o.val < ksSizeA → b ≠ wa (L.ksb s) o := by
    intro o ho heq
    apply hF.disj_ks b hb
    rw [heq, wa_valP, Nat.mod_eq_of_lt (by omega)]
    omega
  have hnode : ∀ c : U64, c.val < 128 → ∀ o : U64, o.val < 128 → b ≠ L.nodeAt s c o := by
    intro c hc o ho
    obtain ⟨k, hk, hne⟩ := nodeAt_eq_wa_ksbA (L := L) s c o hc (by omega)
    rw [hne]; exact hks k hk
  have hne_vc : ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64 := by
    intro v hv
    refine ⟨fun e => hV.disj_ub b ?_ hb, fun e => hV.disj_ub b ?_ hb⟩
    · rw [e]
      have h0 : v = wa v 0#u64 := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
      rw [h0]; exact vcpuHdr_in_vcPage hv (by decide) (by decide)
    · rw [e]; exact vcpuHdr_in_vcPage hv (by decide) (by decide)
  intro hf
  cases hf with
  | slot y _ hy hw =>
    obtain ⟨h0, h8, h16, h24⟩ := hU.disj_slotW b hb y hy
    rcases hw with he | he | he | he
    · exact h0 he
    · exact h8 he
    · exact h16 he
    · exact h24 he
  | nslot _ hn =>
    cases hn with
    | node c _ hc ho =>
      rcases ho with he | he | he | he
      · exact hnode c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) he
      · exact hnode c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) he
      · exact hnode c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) he
      · exact hnode c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) he
    | cur _ ho =>
      rcases ho with he | he
      · exact hnode (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) he
      · exact hnode (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) he
    | tcb t _ ht ho =>
      rcases ho with he | he | he | he | he
      · exact hF.disj_tcb b hb t ht 3328#u64 (by decide) (by rw [← stA_eq]; exact he)
      · exact hF.disj_tcb b hb t ht 3464#u64 (by decide) (by unfold scA at he; exact he)
      · exact hF.disj_tcb b hb t ht 3520#u64 (by decide) (by unfold affA at he; exact he)
      · exact hF.disj_tcb b hb t ht 3664#u64 (by decide) he
      · exact hF.disj_tcb b hb t ht 3672#u64 (by decide) (by rw [← runVcpuA]; exact he)
    | sc c hc =>
      exact hF.disj_sc _ hb c hc 24#u64 (by decide) rfl
    | vcpu v _ hv ho =>
      rcases ho with he | he
      · exact (hne_vc v hv).1 he
      · exact (hne_vc v hv).2 he
    | irq i hi =>
      apply hF.disj_ks _ hb
      have hval : (irqWordA (L.ksb s) i).val = (L.ksb s).val + 224 + 8 * i.val := by
        have hk := (L.ksb s).hBounds
        simp only [ksSizeA] at hksFit
        unfold irqWordA irqOffA
        simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
          U64.numBits, UScalar.size, UScalarTy.numBits] at hk ⊢
        have h224 : (224#u64 : U64).val = 224 := rfl
        have h8 : (8#u64 : U64).val = 8 := rfl
        rw [h224, h8]; omega
      rw [hval]; simp only [ksSizeA]; omega
    | cur2 _ ho =>
      rcases ho with he | he
      · exact hnode (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) he
      · exact hnode (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) he
    | glob _ ho =>
      rcases ho with he | he
      · exact hks 8#u64 (by unfold ksSizeA; decide) he
      · exact hks 16#u64 (by unfold ksSizeA; decide) he
    | tcb2 t _ ht ho =>
      rcases ho with he | he
      · exact hF.disj_tcb b hb t ht 3448#u64 (by decide) (by unfold prioA at he; exact he)
      · exact hF.disj_tcb b hb t ht 3432#u64 (by decide) (by unfold domA at he; exact he)
    | sc2 c hc =>
      exact hF.disj_sc _ hb c hc 72#u64 (by decide) rfl
    | vs _ h => exact hU.disj_vs b hb _ h
    | ext _ h => exact hU.disj_ext b hb h

/-- `setUm` (updating only `machineState.underlyingMemory`) preserves `JAtZAX` untouched. -/
theorem JAtZAX.of_setUm {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A}
    {σ : State Unit} {m : Fl4SpecA64.McState}
    (J : JAtZAX (L := L) AR Z s a σ m) (um' : Word → Word8) :
    JAtZAX (L := L) AR Z s a (setUm σ um') m :=
  J.of_spec ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
    fun _ _ => rfl, fun _ _ h _ => h, rfl, rfl⟩

/-- **Atomic user-frame word store on `VcpuXferStateA`**: writing `w` at `b ∈ Ub` paired with
`setUm σ (storeMem um (specPtr b) w.bv)` preserves the entire 6-part `VcpuXferStateA` bundle! -/
theorem VcpuXferStateA.ub_wr {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {b : U64} (hb : b ∈ Ub) (w : U64) :
    VcpuXferStateA (L := L) AR Z OS Ub m a (L.wr s b w)
      (setUm σ (storeMem σ.machineState.underlyingMemory (specPtr b) w.bv)) := by
  have hba : Aligned b := X.fmem.aligned b hb
  have hw : WritesIn st s (L.wr s b w) (· = b) := writesIn_wrA s b w hba
  have hnf : ¬ FootA (L := L) Z s b :=
    not_footA_of_ubA X.vcpu.place X.fmem hU X.j.1.ksFit hCs hcpu hb
  have hJ1 : JAtZAX (L := L) AR Z (L.wr s b w) a σ m :=
    X.j.of_writesIn hw (fun q hq => by subst hq; exact hnf) hfa
  have hJ2 := JAtZAX.of_setUm hJ1 (storeMem σ.machineState.underlyingMemory (specPtr b) w.bv)
  have hosKeep : OSKeep st OS s (L.wr s b w) := by
    intro y hy
    have hal := hU.al_os y hy
    obtain ⟨h0, h8, h16, h24⟩ := X.fmem.disj_os b hb y hy
    exact ⟨mem_wr_neA hba hal h0,
      mem_wr_neA hba (aligned_wa hal 8#u64 (by decide)) h8,
      mem_wr_neA hba (aligned_wa hal 16#u64 (by decide)) h16,
      mem_wr_neA hba (aligned_wa hal 24#u64 (by decide)) h24⟩
  have hTr' : TreeA st OS Z.G.chains Z.G.par (L.wr s b w) := X.tr.keepO hosKeep
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem (L.wr s b w)) y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hosKeep y hy; unfold capAtA; rw [h0, h8]
  have hCar' : CarryA Z (L.mem (L.wr s b w))
      (setUm σ (storeMem σ.machineState.underlyingMemory (specPtr b) w.bv)) := by
    refine ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
      X.car.2.of_keepA (fun _ _ _ h => ⟨_, h⟩) (fun _ _ h => ⟨_, h⟩) fun y hy => ?_⟩
    rw [hcap_os y ((X.tr.lk.members y).1 hy).1]
    exact CapFinEqA.refl _
  have hV' := X.vcpu.frame_ub_wrA X.fmem X.j.1.ksFit hCs hIdleT hb w
  have hF' := storeWordOffs_frameMemA X.fmem hU.al_os hb w
  have hR' : TcbRegsRelA (L.mem (L.wr s b w))
      (setUm σ (storeMem σ.machineState.underlyingMemory (specPtr b) w.bv)) Z.T := by
    intro t ht x hkt r
    have hlt : (regIdxA r).val < 37 := regIdxA_lt r
    have hm8 : (core.num.U64.wrapping_mul (regIdxA r) 8#u64).val = (regIdxA r).val * 8 := by
      rw [wm_valP]; change (regIdxA r).val * 8 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have hK_val : (wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)).val = 256 + (regIdxA r).val * 8 := by
      rw [wa_valP, hm8]; change (256 + (regIdxA r).val * 8) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
    have hK : (wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)).val < 4096 := by
      rw [hK_val]; omega
    have hreg_eq : Endp.regA t (regIdxA r) = wa t (wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)) := by
      apply u64_eq_of_bv_eq
      have hwa_bv : ∀ x y : U64, (wa x y).bv = x.bv + y.bv := fun x y => by
        apply BitVec.eq_of_toNat_eq; change (wa x y).val = (x.bv + y.bv).toNat
        rw [wa_valP, BitVec.toNat_add]; rfl
      unfold Endp.regA layout.tcb.REGS
      simp only [hwa_bv, BitVec.add_assoc]
    have hne : Endp.regA t (regIdxA r) ≠ b := fun e =>
      X.fmem.disj_tcb b hb t ht _ hK (hreg_eq ▸ e.symm)
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]
      have hta := hU.tcb_al t ht
      have hal_t : Aligned t := by
        unfold Aligned; have := hta.align; omega
      exact aligned_wa hal_t _ (by rw [hK_val]; omega)
    rw [mem_wr_neA hba hal_r hne.symm]
    exact X.regs t ht x hkt r
  exact ⟨hJ2, hTr', hCar', hV', hF', hR'⟩

theorem regA_eq_wa_KA (t : U64) (r : Register) :
    let K := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)
    K.val = 256 + (regIdxA r).val * 8 ∧ Endp.regA t (regIdxA r) = wa t K := by
  have hlt : (regIdxA r).val < 37 := regIdxA_lt r
  have hm8 : (core.num.U64.wrapping_mul (regIdxA r) 8#u64).val = (regIdxA r).val * 8 := by
    rw [wm_valP]; change (regIdxA r).val * 8 % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hKval : (wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)).val = 256 + (regIdxA r).val * 8 := by
    rw [wa_valP, hm8]; change (256 + (regIdxA r).val * 8) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hKval, ?_⟩
  apply u64_eq_of_bv_eq
  have hwa_bv : ∀ x y : U64, (wa x y).bv = x.bv + y.bv := fun x y => by
    apply BitVec.eq_of_toNat_eq; change (wa x y).val = (x.bv + y.bv).toNat
    rw [wa_valP, BitVec.toNat_add]; rfl
  unfold Endp.regA layout.tcb.REGS
  simp only [hwa_bv, BitVec.add_assoc]

/-- **Atomic non-link VCPU write on `VcpuXferStateA`**: writing inside `VcPage Z.V` off `{v, wa v 24}`
paired with `updKSc σ (specPtr vc) (.archObj (.vcpu v'))` preserves `VcpuXferStateA`! -/
theorem VcpuXferStateA.vc_nonlink_wr {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s s' : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hExt : ∀ b, VcPage Z.V b → ¬ ExtFootE Z.X Z.Y Z.T2 b)
    (hSw : ∀ b, VcPage Z.V b → ∀ y, SlotWA Z.th y →
      b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hU : UbFootDisjA Z OS Ub)
    {W : U64 → Prop} (hw : WritesIn st s s' W)
    (hWvc : ∀ b, W b → VcPage Z.V b ∧ ∀ v ∈ Z.V, b ≠ v ∧ b ≠ wa v 24#u64)
    {vc : U64} (hvc : vc ∈ Z.V) {v v' : Vcpu}
    (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu v)))
    (htcb : v'.vcpuTcb = v.vcpuTcb) (hrc : v'.vcpuExt.runCaller = v.vcpuExt.runCaller)
    (hV' : VcpuRelA (L := L) Z OS Ub s' (updKSc σ (specPtr vc) (.archObj (.vcpu v')))) :
    VcpuXferStateA (L := L) AR Z OS Ub m a s' (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) := by
  obtain ⟨hJ', hTr', hCarF⟩ :=
    vcpuNonLinkWr_frameA X.j X.tr X.vcpu.place hCs hcpu hExt hSw hfa hw hWvc hvc hk htcb hrc hsub
  have hF' : FrameMemRelA Z OS Ub (L.ksb s') (L.mem s')
      (updKSc σ (specPtr vc) (.archObj (.vcpu v'))).machineState.underlyingMemory := by
    have hks' : L.ksb s' = L.ksb s := hw.1
    have hosKeep : ∀ y ∈ OS, capAtA (L.mem s') y = capAtA (L.mem s) y := fun y hy => by
      have hal := hU.al_os y hy
      have hdisj : ∀ b, W b → b ≠ y ∧ b ≠ wa y 8#u64 := fun b hb => by
        obtain ⟨h1, h2, -, -⟩ := X.vcpu.place.disj_os b (hWvc b hb).1 y hy; exact ⟨h1, h2⟩
      unfold capAtA
      rw [hw.2.2 y hal (fun h => (hdisj y h).1 rfl),
          hw.2.2 (wa y 8#u64) (aligned_wa hal 8#u64 (by decide)) (fun h => (hdisj _ h).2 rfl)]
    refine ⟨X.fmem.aligned, fun b hb => ?_, fun y hy ptr sz r mp s2 asid va hc => ?_,
      X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc, ?_⟩
    · rw [hw.2.2 b (X.fmem.aligned b hb) (fun h => X.vcpu.place.disj_ub b (hWvc b h).1 hb)]
      exact X.fmem.agree b hb
    · rw [hosKeep y hy] at hc; exact X.fmem.frames y hy ptr sz r mp s2 asid va hc
    · rw [hks']; exact X.fmem.disj_ks
  have hR' : TcbRegsRelA (L.mem s') (updKSc σ (specPtr vc) (.archObj (.vcpu v'))) Z.T := by
    intro t ht x hkt r
    have hne_sp : specPtr t ≠ specPtr vc := by
      intro e; rw [e, updKSc_same] at hkt; cases hkt
    dsimp only [updKSc] at hkt; rw [Function.update_of_ne hne_sp] at hkt
    have hlt : (regIdxA r).val < 37 := regIdxA_lt r
    obtain ⟨hKval, hreg_eq⟩ := regA_eq_wa_KA t r
    have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
      rw [hreg_eq]
      have hta := hU.tcb_al t ht
      have hal_t : Aligned t := by unfold Aligned; have := hta.align; omega
      exact aligned_wa hal_t _ (by omega)
    have hnotW : ¬ W (Endp.regA t (regIdxA r)) := by
      intro hW
      obtain ⟨v0, hv0, ov, hov, _, hveq⟩ := (hWvc _ hW).1
      exact X.vcpu.place.disj_tcb v0 hv0 t ht ov _ hov (by omega) (hveq.symm.trans hreg_eq)
    rw [hw.2.2 _ hal_r hnotW]
    exact X.regs t ht x hkt r
  exact ⟨hJ', hTr', hCarF X.car, hV', hF', hR'⟩

/-- **Atomic TCB user-register write on `VcpuXferStateA`**: writing `w` to `Endp.regA t (regIdxA r)` for
`t ∈ Z.T` paired with `ctxUpdA σ (specPtr t) x (setUserReg ...)` preserves `VcpuXferStateA`! -/
theorem VcpuXferStateA.tcb_reg_wr {AR : A → HwRootA → Prop} {Z : XSetsA} {OS Ub : Set U64}
    {m : Fl4SpecA64.McState} {a : A} {s : S} {σ : State Unit}
    (X : VcpuXferStateA (L := L) AR Z OS Ub m a s σ)
    (hU : UbFootDisjA Z OS Ub)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128) (hcpu : (L.cpu s).val < 128)
    (hfa : ∀ q, FootA (L := L) Z s q → Aligned q)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    (hksTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ o : U64, o.val < ksSizeA → wa t K ≠ wa (L.ksb s) o)
    (hSlotTcb : ∀ t ∈ Z.T, ∀ K : U64, 256 ≤ K.val → K.val < 3328 →
      ∀ y, SlotWA Z.th y → wa t K ≠ y ∧ wa t K ≠ wa y 8#u64 ∧ wa t K ≠ wa y 16#u64 ∧ wa t K ≠ wa y 24#u64)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb x)) (r : Register) (w : U64) :
    let uc' : UserContext := { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs r w.bv }
    VcpuXferStateA (L := L) AR Z OS Ub m a (L.wr s (Endp.regA t (regIdxA r)) w)
      (ctxUpdA σ (specPtr t) x uc') := by
  dsimp only
  set K : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r) 8#u64)
  have hlt : (regIdxA r).val < 37 := regIdxA_lt r
  obtain ⟨hKval0, hreg_eq⟩ := regA_eq_wa_KA t r
  have hKval : K.val = 256 + (regIdxA r).val * 8 := hKval0
  have hK1 : 256 ≤ K.val := by omega
  have hK2 : K.val < 3328 := by omega
  have hta : TcbAddr t := hU.tcb_al t ht
  have hal_t : Aligned t := by unfold Aligned; have := hta.align; omega
  have hal_r : Aligned (Endp.regA t (regIdxA r)) := by
    rw [hreg_eq]; exact aligned_wa hal_t _ (by omega)
  have hnf : ¬ FootA (L := L) Z s (wa t K) := by
    have hnode : ∀ c : U64, c.val < 128 → ∀ o : U64, o.val < 128 → wa t K ≠ L.nodeAt s c o := by
      intro c hc o ho
      obtain ⟨k, hk, hne⟩ := nodeAt_eq_wa_ksbA (L := L) s c o hc (by omega)
      rw [hne]; exact hksTcb t ht K hK1 hK2 k hk
    have htcb_ne : ∀ y ∈ Z.T, ∀ o : U64, 3328 ≤ o.val → o.val < 4096 → wa t K ≠ wa y o := by
      intro y hy o h1 h2 heq
      have hya := hU.tcb_al y hy
      exact field_ne hta hya (by omega) h2 (fun _ e => by omega) heq
    intro hf
    generalize hb : wa t K = b at hf
    cases hf with
    | slot y _ hy hw =>
      obtain ⟨h0, h8, h16, h24⟩ := hSlotTcb t ht K hK1 hK2 y hy
      rcases hw with he | he | he | he
      · exact h0 (hb.trans he)
      · exact h8 (hb.trans he)
      · exact h16 (hb.trans he)
      · exact h24 (hb.trans he)
    | nslot _ hn =>
      cases hn with
      | node c _ hc ho =>
        rcases ho with he | he | he | he
        · exact hnode c (hCs c hc) layout.node.CUR_THREAD (by unfold layout.node.CUR_THREAD; decide) (hb.trans he)
        · exact hnode c (hCs c hc) layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide) (hb.trans he)
        · exact hnode c (hCs c hc) layout.node.CUR_SC (by unfold layout.node.CUR_SC; decide) (hb.trans he)
        · exact hnode c (hCs c hc) layout.node.IDLE_SC (by unfold layout.node.IDLE_SC; decide) (hb.trans he)
      | cur _ ho =>
        rcases ho with he | he
        · exact hnode (L.cpu s) hcpu layout.node.SCHED_ACTION (by unfold layout.node.SCHED_ACTION; decide) (hb.trans he)
        · exact hnode (L.cpu s) hcpu layout.node.CUR_TIME (by unfold layout.node.CUR_TIME; decide) (hb.trans he)
      | tcb y _ hy ho =>
        rcases ho with he | he | he | he | he
        · exact htcb_ne y hy 3328#u64 (by decide) (by decide) (by rw [← stA_eq]; exact hb.trans he)
        · exact htcb_ne y hy 3464#u64 (by decide) (by decide) (by unfold scA at he; exact hb.trans he)
        · exact htcb_ne y hy 3520#u64 (by decide) (by decide) (by unfold affA at he; exact hb.trans he)
        · exact htcb_ne y hy 3664#u64 (by decide) (by decide) (hb.trans he)
        · exact htcb_ne y hy 3672#u64 (by decide) (by decide) (by rw [← runVcpuA]; exact hb.trans he)
      | sc c hc =>
        exact hU.tcb_offSc t ht K hK1 hK2 c hc 24#u64 (by decide) hb
      | vcpu v _ hv ho =>
        rcases ho with he | he
        · have h0 : v = wa v 0#u64 := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
          exact X.vcpu.place.disj_tcb v hv t ht 0#u64 K (by decide) (by omega) (h0.symm.trans (hb.trans he).symm)
        · exact X.vcpu.place.disj_tcb v hv t ht 24#u64 K (by decide) (by omega) (hb.trans he).symm
      | irq i hi =>
        exact hksTcb t ht K hK1 hK2 (irqOffA i) (by
          unfold irqOffA ksSizeA
          simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
            UScalar.size, UScalarTy.numBits]
          have h224 : (224#u64 : U64).val = 224 := rfl
          have h8 : (8#u64 : U64).val = 8 := rfl
          rw [h224, h8]; omega) hb
      | cur2 _ ho =>
        rcases ho with he | he
        · exact hnode (L.cpu s) hcpu layout.node.CONSUMED (by unfold layout.node.CONSUMED; decide) (hb.trans he)
        · exact hnode (L.cpu s) hcpu layout.node.REPROGRAM (by unfold layout.node.REPROGRAM; decide) (hb.trans he)
      | glob _ ho =>
        rcases ho with he | he
        · exact hksTcb t ht K hK1 hK2 8#u64 (by unfold ksSizeA; decide) (hb.trans he)
        · exact hksTcb t ht K hK1 hK2 16#u64 (by unfold ksSizeA; decide) (hb.trans he)
      | tcb2 y _ hy ho =>
        rcases ho with he | he
        · exact htcb_ne y hy 3448#u64 (by decide) (by decide) (by unfold prioA at he; exact hb.trans he)
        · exact htcb_ne y hy 3432#u64 (by decide) (by decide) (by unfold domA at he; exact hb.trans he)
      | sc2 c hc =>
        exact hU.tcb_offSc t ht K hK1 hK2 c hc 72#u64 (by decide) hb
      | vs _ h => exact hU.tcb_offVs t ht K hK1 hK2 _ (hb ▸ h)
      | ext _ h => exact hU.tcb_offExt t ht K hK1 hK2 (hb ▸ h)
  have hJ1 : JAtZAX (L := L) AR Z (L.wr s (Endp.regA t (regIdxA r)) w) a σ m :=
    X.j.of_writesIn (writesIn_wrA s (Endp.regA t (regIdxA r)) w hal_r) (fun q hq => by subst hq; rw [hreg_eq]; exact hnf) hfa
  set uc' : UserContext := { x.tcbArch.tcbContext with userRegs := Function.update x.tcbArch.tcbContext.userRegs r w.bv }
  have hJ2 : JAtZAX (L := L) AR Z (L.wr s (Endp.regA t (regIdxA r)) w) a (ctxUpdA σ (specPtr t) x uc') m :=
    hJ1.of_tcbCtxA hkt uc'
  have hosKeep : OSKeep st OS s (L.wr s (Endp.regA t (regIdxA r)) w) := by
    intro y hy
    have hal := hU.al_os y hy
    obtain ⟨h0, h8, h16, h24⟩ := hU.tcb_offOs t ht K hK1 hK2 y hy
    rw [hreg_eq]
    exact ⟨mem_wr_neA (hreg_eq ▸ hal_r) hal h0,
      mem_wr_neA (hreg_eq ▸ hal_r) (aligned_wa hal 8#u64 (by decide)) h8,
      mem_wr_neA (hreg_eq ▸ hal_r) (aligned_wa hal 16#u64 (by decide)) h16,
      mem_wr_neA (hreg_eq ▸ hal_r) (aligned_wa hal 24#u64 (by decide)) h24⟩
  have hTr' : TreeA st OS Z.G.chains Z.G.par (L.wr s (Endp.regA t (regIdxA r)) w) := X.tr.keepO hosKeep
  have hcap_os : ∀ y ∈ OS, capAtA (L.mem (L.wr s (Endp.regA t (regIdxA r)) w)) y = capAtA (L.mem s) y := fun y hy => by
    obtain ⟨h0, h8, -, -⟩ := hosKeep y hy; unfold capAtA; rw [h0, h8]
  have hTy := TyKeepA.ctxUpdA hkt uc'
  have hCar' : CarryA Z (L.mem (L.wr s (Endp.regA t (regIdxA r)) w)) (ctxUpdA σ (specPtr t) x uc') := by
    refine ⟨X.car.1.of_capsA rfl (fun _ h => h) (fun _ h => h) (fun y hy => Or.inl (hcap_os y (hsub y hy))),
      X.car.2.of_keepA hTy.1 hTy.2 fun y hy => ?_⟩
    rw [hcap_os y ((X.tr.lk.members y).1 hy).1]
    exact CapFinEqA.refl _
  have hne_vc : ∀ b, VcPage Z.V b → Endp.regA t (regIdxA r) ≠ b := by
    intro b hb e
    obtain ⟨v0, hv0, ov, hov, _, rfl⟩ := hb
    exact X.vcpu.place.disj_tcb v0 hv0 t ht ov K hov (by omega) (e.symm.trans hreg_eq)
  have hne_tcb_hi : ∀ y ∈ Z.T, ∀ o : U64, 3328 ≤ o.val → o.val < 4096 → Endp.regA t (regIdxA r) ≠ wa y o := by
    intro y hy o h1 h2 e
    rw [hreg_eq] at e
    exact field_ne hta (hU.tcb_al y hy) (by omega) h2 (fun _ h => by omega) e
  have hV' : VcpuRelA (L := L) Z OS Ub (L.wr s (Endp.regA t (regIdxA r)) w) (ctxUpdA σ (specPtr t) x uc') := by
    have hmem_vc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
        L.mem (L.wr s (Endp.regA t (regIdxA r)) w) (wa v o) = L.mem s (wa v o) := by
      intro v hv o ho hal
      exact mem_wr_neA hal_r (aligned_wa (X.vcpu.place.vc_al hv) o hal) (hne_vc _ (vcpuHdr_in_vcPage hv ho hal))
    have hmem_vc0 : ∀ v ∈ Z.V, L.mem (L.wr s (Endp.regA t (regIdxA r)) w) v = L.mem s v := fun v hv => by
      have h0 : v = wa v 0#u64 := by apply UScalar.eq_of_val_eq; rw [wa_valP]; simp
      rw [h0]; exact hmem_vc v hv 0#u64 (by decide) (by decide)
    have hmem_tcb_hi : ∀ y ∈ Z.T, ∀ o : U64, 3328 ≤ o.val → o.val < 4096 → o.val % 8 = 0 →
        L.mem (L.wr s (Endp.regA t (regIdxA r)) w) (wa y o) = L.mem s (wa y o) := by
      intro y hy o h1 h2 hal
      have hya := hU.tcb_al y hy
      have hal_y : Aligned y := by unfold Aligned; have := hya.align; omega
      exact mem_wr_neA hal_r (aligned_wa hal_y o hal) (hne_tcb_hi y hy o h1 h2)
    have hksb' : L.ksb (L.wr s (Endp.regA t (regIdxA r)) w) = L.ksb s := L.ksb_wr _ _ _
    have hkh_vc : ∀ p v, (ctxUpdA σ (specPtr t) x uc').kheap p = some (.archObj (.vcpu v)) ↔
        σ.kheap p = some (.archObj (.vcpu v)) := by
      intro p v
      by_cases ep : p = specPtr t
      · subst ep
        have h1 : (ctxUpdA σ (specPtr t) x uc').kheap (specPtr t) =
            some (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc' } }) := by
          unfold ctxUpdA setObjA; exact Function.update_self _ _ _
        rw [h1, hkt]; constructor <;> (intro h; cases h)
      · have h1 : (ctxUpdA σ (specPtr t) x uc').kheap p = σ.kheap p := by
          unfold ctxUpdA setObjA; exact Function.update_of_ne ep _ _
        rw [h1]
    refine ⟨hJ2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, X.vcpu.arch, ?_⟩
    · intro v hv
      rw [hmem_vc v hv 8#u64 (by decide) (by decide)]; exact X.vcpu.owner v hv
    · intro v hv xv hkv
      rw [hkh_vc] at hkv
      rw [hmem_vc v hv 16#u64 (by decide) (by decide)]; exact X.vcpu.vppi v hv xv hkv
    · intro v hv xv hkv
      rw [hkh_vc] at hkv
      rw [hmem_vc v hv 32#u64 (by decide) (by decide)]; exact X.vcpu.runOff v hv xv hkv
    · intro v hv xv hkv
      rw [hkh_vc] at hkv
      rw [hmem_vc v hv 40#u64 (by decide) (by decide)]; exact X.vcpu.runOut v hv xv hkv
    · intro v hv xv hkv i hi
      rw [hkh_vc] at hkv
      rw [vcpuRegWA, hmem_vc v hv (vcpuRegOffA i) (by rw [vcpuRegOffA_val hi]; omega) (by rw [vcpuRegOffA_val hi]; omega)]
      exact X.vcpu.regs v hv xv hkv i hi
    · intro v hv y hy hnz
      rw [hmem_vc0 v hv] at hy
      obtain ⟨ht', hbv⟩ := X.vcpu.bind_v2t v hv y hy hnz
      exact ⟨ht', by rw [hmem_tcb_hi _ ht' 3664#u64 (by decide) (by decide) (by decide)]; exact hbv⟩
    · intro y hy v hv hnz
      rw [hmem_tcb_hi y hy 3664#u64 (by decide) (by decide) (by decide)] at hv
      obtain ⟨hv', htv⟩ := X.vcpu.bind_t2v y hy v hv hnz
      exact ⟨hv', by rw [hmem_vc0 _ hv']; exact htv⟩
    · intro v hv c hc hnz
      rw [hmem_vc v hv 24#u64 (by decide) (by decide)] at hc
      obtain ⟨ht', hrv⟩ := X.vcpu.run_v2c v hv c hc hnz
      exact ⟨ht', by rw [runVcpuA, hmem_tcb_hi _ ht' 3672#u64 (by decide) (by decide) (by decide)]; exact hrv⟩
    · intro c hc v hv hnz
      rw [runVcpuA, hmem_tcb_hi c hc 3672#u64 (by decide) (by decide) (by decide)] at hv
      obtain ⟨hv', hrc⟩ := X.vcpu.run_c2v c hc v hv hnz
      exact ⟨hv', by rw [hmem_vc _ hv' 24#u64 (by decide) (by decide)]; exact hrc⟩
    · intro c hc hnz
      rw [runVcpuA, hmem_tcb_hi c hc 3672#u64 (by decide) (by decide) (by decide)] at hnz
      rw [stA_eq_wa, hmem_tcb_hi c hc 3328#u64 (by decide) (by decide) (by decide), ← stA_eq_wa]
      exact X.vcpu.run_state c hc hnz
    · intro y hy hnz
      rw [hmem_tcb_hi y hy 3664#u64 (by decide) (by decide) (by decide)] at hnz
      rw [runVcpuA, hmem_tcb_hi y hy 3672#u64 (by decide) (by decide) (by decide)]
      exact X.vcpu.bind_run_disj y hy hnz
    · intro c hc
      have hit := hIdleT c hc
      have hne_idle : Endp.regA t (regIdxA r) ≠ L.nodeAt s c layout.node.IDLE_THREAD := by
        rw [hreg_eq]
        obtain ⟨k, hk, hne⟩ := nodeAt_eq_wa_ksbA (L := L) s c layout.node.IDLE_THREAD (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
        rw [hne]; exact hksTcb t ht K hK1 hK2 k hk
      have hal_idle : Aligned (L.nodeAt s c layout.node.IDLE_THREAD) :=
        hfa _ (FootA.nslot _ (FootNA.node c _ hc (Or.inr (Or.inl rfl))))
      rw [nodeAt_wrA, mem_wr_neA hal_r hal_idle hne_idle,
          runVcpuA,
          hmem_tcb_hi _ hit 3664#u64 (by decide) (by decide) (by decide),
          hmem_tcb_hi _ hit 3672#u64 (by decide) (by decide) (by decide)]
      exact X.vcpu.idle_no_vcpu c hc
    · intro v hv h
      rw [hmem_vc0 v hv, hmem_vc v hv 24#u64 (by decide) (by decide)] at h
      obtain ⟨y, hy, hc⟩ := X.vcpu.live v hv h
      exact ⟨y, hy, by rw [hcap_os y hy]; exact hc⟩
    · rw [hksb']; exact X.vcpu.place
  have hF' : FrameMemRelA Z OS Ub (L.ksb (L.wr s (Endp.regA t (regIdxA r)) w))
      (L.mem (L.wr s (Endp.regA t (regIdxA r)) w)) (ctxUpdA σ (specPtr t) x uc').machineState.underlyingMemory := by
    refine ⟨X.fmem.aligned, fun b hb => ?_, fun y hy ptr sz r' mp s2 asid va hc => ?_,
      X.fmem.disj_os, X.fmem.disj_slots, X.fmem.disj_tcb, X.fmem.disj_sc, ?_⟩
    · rw [mem_wr_neA hal_r (X.fmem.aligned b hb) (fun e => X.fmem.disj_tcb b hb t ht K (by omega) (hreg_eq ▸ e.symm))]
      exact X.fmem.agree b hb
    · rw [hcap_os y hy] at hc; exact X.fmem.frames y hy ptr sz r' mp s2 asid va hc
    · rw [L.ksb_wr]; exact X.fmem.disj_ks
  have hR' : TcbRegsRelA (L.mem (L.wr s (Endp.regA t (regIdxA r)) w)) (ctxUpdA σ (specPtr t) x uc') Z.T := by
    intro y hy xy hky r'
    by_cases ey : y = t
    · subst ey
      have hxy : xy = { x with tcbArch := { x.tcbArch with tcbContext := uc' } } := by
        have h1 : (ctxUpdA σ (specPtr y) x uc').kheap (specPtr y) =
            some (.tcb { x with tcbArch := { x.tcbArch with tcbContext := uc' } }) := by
          unfold ctxUpdA setObjA; exact Function.update_self _ _ _
        rw [h1] at hky; injection hky with hky; injection hky with hky; exact hky.symm
      subst hxy
      by_cases er : r' = r
      · subst er
        rw [L.mem_wr_same hal_r]
        exact (Function.update_self r' w.bv x.tcbArch.tcbContext.userRegs).symm
      · have hne_idx : (regIdxA r').val ≠ (regIdxA r).val := fun e => er (regIdxA_inj e)
        have hlt' : (regIdxA r').val < 37 := regIdxA_lt r'
        set K' : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r') 8#u64)
        obtain ⟨hK'val, hreg'_eq⟩ := regA_eq_wa_KA y r'
        have hal_r' : Aligned (Endp.regA y (regIdxA r')) := by
          rw [hreg'_eq]; exact aligned_wa hal_t _ (by omega)
        have hne_reg : Endp.regA y (regIdxA r) ≠ Endp.regA y (regIdxA r') := by
          rw [hreg'_eq, hreg_eq]
          exact field_ne hta hta (by omega) (by omega) (fun _ e => by omega)
        rw [mem_wr_neA hal_r hal_r' hne_reg]
        change (L.mem s (Endp.regA y (regIdxA r'))).bv = Function.update x.tcbArch.tcbContext.userRegs r w.bv r'
        rw [Function.update_of_ne er]
        exact X.regs y hy x hkt r'
    · have hne_sp : specPtr y ≠ specPtr t := fun e => ey (specPtr_inj e)
      have h1 : (ctxUpdA σ (specPtr t) x uc').kheap (specPtr y) = σ.kheap (specPtr y) := by
        unfold ctxUpdA setObjA; exact Function.update_of_ne hne_sp _ _
      rw [h1] at hky
      have hlt' : (regIdxA r').val < 37 := regIdxA_lt r'
      set K' : U64 := wa 256#u64 (core.num.U64.wrapping_mul (regIdxA r') 8#u64)
      obtain ⟨hK'val, hreg'_eq⟩ := regA_eq_wa_KA y r'
      have hya := hU.tcb_al y hy
      have hal_y : Aligned y := by unfold Aligned; have := hya.align; omega
      have hal_r' : Aligned (Endp.regA y (regIdxA r')) := by
        rw [hreg'_eq]; exact aligned_wa hal_y _ (by omega)
      have hne_reg : Endp.regA t (regIdxA r) ≠ Endp.regA y (regIdxA r') := by
        rw [hreg'_eq, hreg_eq]
        exact field_ne hta hya (by omega) (by omega) (fun e _ => ey e.symm)
      rw [mem_wr_neA hal_r hal_r' hne_reg]
      exact X.regs y hy xy hky r'
  exact ⟨hJ2, hTr', hCar', hV', hF', hR'⟩

end xfer_frame

/-! ## Section 1: `vcpu.read_vgic_frame` refinement -/

section read_vgic
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem al3_of_frameWinA {Z : XSetsA} {OS Ub : Set U64} {ksb : U64} {mem : U64 → U64} {um : Word → Word8}
    (hF : FrameMemRelA Z OS Ub ksb mem um) {frame : U64} (hWin : FrameWinA Ub frame) :
    ∀ k < 128, bufAddr (specPtr frame) k &&& mask 3 = 0 :=
  fun k hk => al3_of_aligned_bufAddr (by have := hWin.1; omega) (hF.aligned _ (hWin.2 k hk))

/-- Specification of `readVgicFrame` on a state `σ`. -/
theorem readVgicFrame_eqA (frame : U64) (σ : State Unit)
    (hal : ∀ k < 128, bufAddr (specPtr frame) k &&& mask 3 = 0) :
    let lrs := (List.range fl4NumLrs).map fun i => loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + i))
    let hcr := loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)
    let san := lrs.map fun w => sanitizeVgicLr w fl4GicV3
    readVgicFrame (specPtr frame) σ =
      ({(if san.all Option.isSome then some (sanitizeVgicHcr hcr fl4GicV3, san.map fun o => o.getD 0) else none, σ)}, False) := by
  dsimp only
  unfold readVgicFrame
  have hmap : ∀ (xs : List Nat), (∀ i ∈ xs, i < 16) →
      NonDet.mapM (fun i => loadWordOffs (Z := Unit) (specPtr frame) (vrVgicLr0 + i)) xs σ =
      ({(xs.map fun i => loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + i)), σ)}, False) := by
    intro xs hxs; induction xs with
    | nil => rfl
    | cons a tl ih =>
      unfold NonDet.mapM
      have ha16 : a < 16 := hxs a (List.mem_cons_self ..)
      change (loadWordOffs (Z := Unit) (specPtr frame) (vrVgicLr0 + a) >>= fun b =>
          NonDet.mapM (fun i => loadWordOffs (Z := Unit) (specPtr frame) (vrVgicLr0 + i)) tl >>= fun bs =>
          NonDet.pure (b :: bs)) σ = _
      rw [nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) (vrVgicLr0 + a) σ (hal _ (by unfold vrVgicLr0; omega))),
          nd_bind_oneSc (ih (fun i hi => hxs i (List.mem_cons_of_mem _ hi)))]; rfl
  rw [nd_bind_oneSc (hmap (List.range fl4NumLrs) (fun i hi => by have := fl4NumLrs_le_16; rw [List.mem_range] at hi; omega)),
      nd_bind_oneSc (loadWordOffs_eqA (specPtr frame) vrVgicHcr σ (hal _ (by unfold vrVgicHcr; decide)))]
  split <;> rfl

/-- **`vcpu.read_vgic_frame` refines `readVgicFrame`**: returns `ok none` iff the spec returns
`none`, and `ok (some (hcr, arr))` iff the spec returns `some (hcr.bv, lrsList)` with matching
`lrsList` elements at `0 .. fl4NumLrs - 1`. -/
theorem read_vgic_frame_refinesA {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit}
    (hF : FrameMemRelA Z OS Ub (L.ksb s) (L.mem s) σ.machineState.underlyingMemory)
    {frame : U64} (hWin : FrameWinA Ub frame) :
    vcpu.read_vgic_frame st s frame ⟨BitVec.ofNat 64 fl4NumLrs⟩ fl4GicV3 ⦃ res =>
      match res with
      | none => readVgicFrame (specPtr frame) σ = ({(none, σ)}, False)
      | some (hcr, arr) =>
        ∃ lrsList : List Word,
          lrsList.length = fl4NumLrs ∧
          (∀ j (hj : j < fl4NumLrs), (arr.val[j]!).bv = lrsList[j]!) ∧
          readVgicFrame (specPtr frame) σ = ({(some (hcr.bv, lrsList), σ)}, False) ⦄ := by
  have hlrs16 : fl4NumLrs ≤ 16 := fl4NumLrs_le_16
  have hlrs_val : (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val = fl4NumLrs := by
    change (BitVec.ofNat 64 fl4NumLrs).toNat = fl4NumLrs
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let rawLr : Nat → Word := fun j =>
    loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + j))
  let sanLr : Nat → Option Word := fun j => sanitizeVgicLr (rawLr j) fl4GicV3
  let hcrWord : Word := loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) vrVgicHcr)
  have hmem_word : ∀ k, k < 128 →
      (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * k)⟩)).bv =
        loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) k) := by
    intro k hk
    have h1 := hF.agree _ (hWin.2 k hk)
    rw [specPtr_wa_wordA (by have := hWin.1; omega)] at h1
    exact h1
  unfold vcpu.read_vgic_frame vcpu.read_vgic_frame_loop
  let Inv : (Array U64 16#usize × U64) → Prop := fun (out, i) =>
    i.val ≤ fl4NumLrs ∧
    ∀ j, j < i.val → ∃ w, sanLr j = some w ∧ (out.val[j]!).bv = w
  let Post : Option (U64 × Array U64 16#usize) → Prop := fun res =>
    match res with
    | none => readVgicFrame (specPtr frame) σ = ({(none, σ)}, False)
    | some (hcr, arr) =>
      ∃ lrsList : List Word,
        lrsList.length = fl4NumLrs ∧
        (∀ j (hj : j < fl4NumLrs), (arr.val[j]!).bv = lrsList[j]!) ∧
        readVgicFrame (specPtr frame) σ = ({(some (hcr.bv, lrsList), σ)}, False)
  apply loop.spec_decr_nat (measure := fun p => fl4NumLrs - p.2.val) (inv := Inv) (post := Post)
  swap
  · exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨out, i⟩ ⟨hle, hprev⟩
  dsimp only
  unfold vcpu.read_vgic_frame_loop.body
  by_cases hlt : i < ⟨BitVec.ofNat 64 fl4NumLrs⟩
  · have hilt : i.val < fl4NumLrs := by
      have : i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val := hlt; omega
    have hi16 : i < 16#u64 := by change i.val < 16; omega
    rw [if_pos hlt, if_pos hi16, lift_ok, bind_ok]
    have hr_val : (wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val = vrVgicLr0 + i.val := by
      rw [wa_valP]
      have h48 : fl4_abi.consts.vcpu_reg.VGIC_LR0.val = 48 := by unfold fl4_abi.consts.vcpu_reg.VGIC_LR0; rfl
      rw [h48]; unfold vrVgicLr0; exact Nat.mod_eq_of_lt (by omega)
    rw [u64_mul_ok (by rw [hr_val]; change (vrVgicLr0 + i.val) * 8 < 2 ^ 64; unfold vrVgicLr0; omega), bind_ok, lift_ok, bind_ok, L.read_eq, bind_ok]
    have hmul_eq : (⟨BitVec.ofNat 64 ((wa fl4_abi.consts.vcpu_reg.VGIC_LR0 i).val * 8#u64.val)⟩ : U64) =
        ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩ := by
      congr 1; rw [hr_val]; congr 1; change (vrVgicLr0 + i.val) * 8 = 8 * (vrVgicLr0 + i.val); omega
    rw [hmul_eq, vcpu_sanitize_vgic_lr_eqA, bind_ok]
    have hval_bv : (L.mem s (wa frame ⟨BitVec.ofNat 64 (8 * (vrVgicLr0 + i.val))⟩)).bv = rawLr i.val :=
      hmem_word (vrVgicLr0 + i.val) (by unfold vrVgicLr0; omega)
    rw [hval_bv]
    cases hsan : sanLr i.val with
    | none =>
      have hsan' : sanitizeVgicLr (rawLr i.val) fl4GicV3 = none := hsan
      rw [hsan']
      simp only [Option.map_none, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
      dsimp only [Post]
      rw [readVgicFrame_eqA _ _ (al3_of_frameWinA hF hWin)]
      have hall_false : ((List.range fl4NumLrs).map fun k =>
          sanitizeVgicLr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + k))) fl4GicV3).all Option.isSome = false := by
        rw [List.all_eq_false]
        exact ⟨none, List.mem_map.2 ⟨i.val, List.mem_range.2 hilt, hsan'⟩, by decide⟩
      rw [List.map_map]
      change ({(if ((List.range fl4NumLrs).map fun k =>
          sanitizeVgicLr (loadWordAt σ.machineState.underlyingMemory (bufAddr (specPtr frame) (vrVgicLr0 + k))) fl4GicV3).all Option.isSome
          then _ else none, σ)}, False) = ({(none, σ)}, False)
      rw [hall_false]; rfl
    | some w =>
      have hsan' : sanitizeVgicLr (rawLr i.val) fl4GicV3 = some w := hsan
      rw [hsan']
      simp only [Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift_ok]
      have hcast_val : (UScalar.cast .Usize i).val = i.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        simp only [UScalar.size, UScalarTy.numBits]
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      have hlen16 : out.val.length = 16 := by
        have h16 : (16#usize : Usize).val = 16 := rfl
        have := out.property; omega
      rw [eq_of_spec_fd (Array.update_spec out (UScalar.cast .Usize i) (⟨w⟩ : U64)
            (by rw [hcast_val]; change i.val < out.val.length; omega)),
          bind_ok, u64_add_ok (by change i.val + 1 < 2 ^ 64; omega), bind_ok, WP.spec_ok]
      have hi1_val : (⟨BitVec.ofNat 64 (i.val + 1#u64.val)⟩ : U64).val = i.val + 1 := by
        change (BitVec.ofNat 64 (i.val + 1)).toNat = i.val + 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨by rw [hi1_val]; omega, fun j hj => ?_⟩, by rw [hi1_val]; omega⟩
      rw [hi1_val] at hj
      have hset_val : (out.set (UScalar.cast .Usize i) (⟨w⟩ : U64)).val = out.val.set i.val ⟨w⟩ := by
        rw [Aeneas.Std.Array.set_val_eq, hcast_val]
      by_cases hji : j = i.val
      · subst hji
        refine ⟨w, hsan, ?_⟩
        have hlt_out : i.val < out.val.length := by omega
        rw [hset_val, getElem!_pos _ _ (by rw [List.length_set]; exact hlt_out),
            List.getElem_set_self (by rw [List.length_set]; exact hlt_out)]
      · obtain ⟨wj, hsj, hgj⟩ := hprev j (by omega)
        refine ⟨wj, hsj, ?_⟩
        have hlt_j : j < out.val.length := by omega
        rw [hset_val, getElem!_pos _ _ (by rw [List.length_set]; exact hlt_j),
            List.getElem_set_ne (Ne.symm hji) (by rw [List.length_set]; exact hlt_j), ← getElem!_pos out.val j hlt_j]
        exact hgj
  · rw [if_neg hlt]
    have hieq : i.val = fl4NumLrs := by
      have : ¬ i.val < (⟨BitVec.ofNat 64 fl4NumLrs⟩ : U64).val := hlt; omega
    have hvhcr_val : fl4_abi.consts.vcpu_reg.VGIC_HCR.val = vrVgicHcr := by
      unfold fl4_abi.consts.vcpu_reg.VGIC_HCR vrVgicHcr; rfl
    rw [u64_mul_ok (by rw [hvhcr_val]; unfold vrVgicHcr; decide), bind_ok, lift_ok, bind_ok,
        L.read_eq, bind_ok, vcpu_sanitize_vgic_hcr_eqA, bind_ok, WP.spec_ok]
    dsimp only [Post]
    have hmul_hcr : (⟨BitVec.ofNat 64 (fl4_abi.consts.vcpu_reg.VGIC_HCR.val * 8#u64.val)⟩ : U64) =
        ⟨BitVec.ofNat 64 (8 * vrVgicHcr)⟩ := by
      congr 1; rw [hvhcr_val]; rfl
    rw [hmul_hcr, hmem_word vrVgicHcr (by unfold vrVgicHcr; decide)]
    let lrsList := (List.range fl4NumLrs).map fun j => (sanLr j).getD 0
    refine ⟨lrsList, by simp only [lrsList, List.length_map, List.length_range], fun j hj => ?_, ?_⟩
    · obtain ⟨wj, hsj, hgj⟩ := hprev j (by omega)
      have hget : lrsList[j]! = (sanLr j).getD 0 := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
      rw [hget, hsj, Option.getD_some]; exact hgj
    · rw [readVgicFrame_eqA _ _ (al3_of_frameWinA hF hWin)]
      have hall_true : ((List.range fl4NumLrs).map fun k => sanLr k).all Option.isSome = true := by
        rw [List.all_eq_true]
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
        obtain ⟨wj, hsj, -⟩ := hprev j (by rw [List.mem_range] at hj; omega)
        rw [hsj]; rfl
      rw [List.map_map]
      change ({(if ((List.range fl4NumLrs).map fun k => sanLr k).all Option.isSome
          then some (sanitizeVgicHcr hcrWord fl4GicV3, ((List.range fl4NumLrs).map fun k => sanLr k).map fun o => o.getD 0)
          else none, σ)}, False) = _
      rw [hall_true, if_pos rfl, List.map_map]; rfl

end read_vgic


end
end Fl4ProofsA64.P3.Vcpu
