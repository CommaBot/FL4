/-
P3 (aarch64, A64-P3 S4 W1): **VCPU full state relation (`VcpuRelA`), placement (`VcPage`, `VcPlacedA`),
platform premises (`VcpuPlatAgreeA`, `VcpuArchKeepsA`), top postcondition (`VcpuTopPostA`),
concrete VCPU helper specs, framing lemmas, and local-core `TS_RUNNING_VM` notification signal
companion (`send_signal_idle_bound_vm_localA`)**.

Named premises defined here (contract §4.3–§4.4):
- `[P] VcpuPlatAgreeA ar`: hardware `vcpu_midr`, `vcpu_vgic_vtr`, and `vcpu_gic_version` agree
  with `Fl4SpecA64.fl4A64Platform` and `Fl4SpecA64.config_ARM_GIC_V3`.
- `[P] VcpuArchKeepsA ar AR`: `vcpu_flush`, `vcpu_flush_state`, `fpu_flush`, `fpu_release`, and
  `mask_irq` preserve `AR · h`.
- `[S]` local-core affinity hypotheses on `remote_tcb_stall` / `stall_vcpu` / `kick_guest`.
-/
import Fl4ProofsA64.P3.VcpuSpecA
import Fl4ProofsA64.P3.FrReplyA
import Fl4ProofsA64.P3.ScArchSwA
import Fl4ProofsA64.P3.NtfnSendA

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Vcpu

open Fl4Spec Fl4SpecA64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## VCPU word addresses, 4 KiB page placement, and `VcpuRelA` -/

/-- Byte offset of VCPU register `i` (`0x40 + 8 * i`). -/
def vcpuRegOffA (i : Nat) : U64 := ⟨BitVec.ofNat 64 (64 + 8 * i)⟩

/-- Word address of VCPU register `i` inside VCPU object `v`. -/
def vcpuRegWA (v : U64) (i : Nat) : U64 := wa v (vcpuRegOffA i)

/-- Every 8-byte-aligned word inside any 4 KiB VCPU page in `V`. -/
def VcPage (V : Set U64) (b : U64) : Prop :=
  ∃ v ∈ V, ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa v o

/-- Full 4 KiB VCPU page alignment and disjointness from all other kernel/user regions
(contract §4.1 field 7). -/
structure VcPlacedA (Z : XSetsA) (OS Ub : Set U64) (ksb : U64) : Prop where
  al : ∀ v ∈ Z.V, v ≠ 0#u64 ∧ v.val % 4096 = 0 ∧ v.val + 4096 ≤ 2 ^ 64
  al_t : ∀ t ∈ Z.T, Aligned t
  al_os : ∀ y ∈ OS, Aligned y
  al_slot : ∀ y, IsSlotA Z.th y → Aligned y
  al_ksb : Aligned ksb
  disj_os : ∀ b, VcPage Z.V b → ∀ y ∈ OS,
    b ≠ y ∧ b ≠ wa y 8#u64 ∧ b ≠ wa y 16#u64 ∧ b ≠ wa y 24#u64
  disj_slots : ∀ b, VcPage Z.V b → ∀ y, IsSlotA Z.th y → b ≠ y ∧ b ≠ wa y 8#u64
  disj_tcb : ∀ v ∈ Z.V, ∀ t ∈ Z.T, ∀ ov ot : U64, ov.val < 4096 → ot.val < 4096 → wa v ov ≠ wa t ot
  disj_sc : ∀ v ∈ Z.V, ∀ c ∈ Z.C, ∀ ov oc : U64, ov.val < 4096 → oc.val < 4096 → wa v ov ≠ wa c oc
  disj_ks : ∀ b, VcPage Z.V b → ¬ (ksb.val ≤ b.val ∧ b.val < ksb.val + ksSizeA)
  disj_vs : ∀ b, VcPage Z.V b → ¬ VsFootA Z.Pp Z.S1 Z.Y ksb b
  disj_ub : ∀ b, VcPage Z.V b → b ∉ Ub

theorem aligned_wa {a : U64} (ha : Aligned a) (o : U64) (ho : o.val % 8 = 0) : Aligned (wa a o) := by
  change (wa a o).val % 8 = 0
  rw [wa_valP]
  have h8 : (a.val + o.val) % 8 = 0 := by change a.val % 8 = 0 at ha; omega
  have hm : (a.val + o.val) % 2 ^ 64 % 8 = (a.val + o.val) % 8 :=
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)
  omega

theorem stA_eq_wa (t : U64) : stA t = wa t 3328#u64 := by
  unfold stA layout.tcb.STATE layout.tcb.F; rfl

theorem u64_eq_of_bv_eq {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

theorem u64_add_ok {x y : U64} (hlt : x.val + y.val < 2 ^ 64) :
    x + y = ok ⟨BitVec.ofNat 64 (x.val + y.val)⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.add_spec (x := x) (y := y)
    (by simp [U64.max, U64.numBits, UScalar.size, UScalarTy.numBits]; omega)) ?_
  intro r hr
  apply UScalar.eq_of_val_eq
  rw [hr]
  change x.val + y.val = (BitVec.ofNat 64 (x.val + y.val)).toNat
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt hlt).symm

theorem u64_shl_ok {x y : U64} (hy : y.val < 64) :
    (x <<< y) = ok ⟨x.bv <<< y.val⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.ShiftLeft_spec (x := x) (y := y) hy) ?_
  intro r hr
  exact u64_eq_of_bv_eq hr.2

theorem u64_shl_i32_ok {x : U64} {y : I32} (hy0 : 0 ≤ y.val) (hy64 : y.val < 64) :
    (x <<< y) = ok ⟨x.bv <<< y.val.toNat⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec (x := x) (y := y) hy0 hy64) ?_
  intro r hr
  exact u64_eq_of_bv_eq hr.2

theorem u64_shr_i32_ok {x : U64} {y : I32} (hy0 : 0 ≤ y.val) (hy64 : y.val < 64) :
    (x >>> y) = ok ⟨x.bv >>> y.val.toNat⟩ := by
  apply eq_of_spec_fd
  refine WP.spec_mono (U64.ShiftRight_IScalar_spec (x := x) (y := y) hy0 hy64) ?_
  intro r hr
  exact u64_eq_of_bv_eq hr.2

theorem mem_wr_neA {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {s : S} {a v b : U64} (ha : Aligned a) (hb : Aligned b) (hne : a ≠ b) :
    L.mem (L.wr s a v) b = L.mem s b :=
  L.mem_wr_ne ha hb (fun h => hne (UScalar.eq_of_val_eq h))

theorem VcPlacedA.vc_al {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {v : U64} (hv : v ∈ Z.V) : Aligned v := by
  obtain ⟨_, h4k, _⟩ := hP.al v hv
  change v.val % 8 = 0; omega

theorem VcPlacedA.vcPage_al {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {b : U64} (hb : VcPage Z.V b) : Aligned b := by
  rcases hb with ⟨v, hv, o, _, ho8, rfl⟩
  exact aligned_wa (hP.vc_al hv) o ho8

theorem VcPlacedA.node_al {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S}
    (hP : VcPlacedA Z OS Ub (L.ksb s)) (c o : U64) (ho : o.val % 8 = 0) :
    Aligned (L.nodeAt s c o) := by
  have hks8 : (L.ksb s).val % 8 = 0 := hP.al_ksb
  change (L.nodeAt s c o).val % 8 = 0
  simp only [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
    U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits]
  have h223 : (223488#u64 : U64).val = 223488 := rfl
  have h4288 : (4288#u64 : U64).val = 4288 := rfl
  rw [h223, h4288]
  have hm : ∀ x : Nat, x % 2 ^ 64 % 8 = x % 8 :=
    fun x => Nat.mod_mod_of_dvd x (by decide : 8 ∣ 2 ^ 64)
  rw [hm]
  have h1 : (((L.ksb s).val + 223488) % 2 ^ 64) % 8 = 0 := by rw [hm]; omega
  have h2 : ((c.val * 4288) % 2 ^ 64) % 8 = 0 := by rw [hm]; omega
  have h3 : ((((L.ksb s).val + 223488) % 2 ^ 64 + (c.val * 4288) % 2 ^ 64) % 2 ^ 64) % 8 = 0 := by
    rw [hm]; omega
  omega

/-- Distinct VCPUs in `Z.V` have disjoint 4 KiB pages. -/
theorem VcPlacedA.disj_vcpu {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {v₁ v₂ ov₁ ov₂ : U64}
    (hv₁ : v₁ ∈ Z.V) (hv₂ : v₂ ∈ Z.V) (hne : v₁ ≠ v₂)
    (ho₁ : ov₁.val < 4096) (ho₂ : ov₂.val < 4096) :
    wa v₁ ov₁ ≠ wa v₂ ov₂ := by
  intro heq
  obtain ⟨_, hal₁, hfit₁⟩ := hP.al v₁ hv₁
  obtain ⟨_, hal₂, hfit₂⟩ := hP.al v₂ hv₂
  have h1 : (wa v₁ ov₁).val = v₁.val + ov₁.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (wa v₂ ov₂).val = v₂.val + ov₂.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have hval := congrArg UScalar.val heq
  rw [h1, h2] at hval
  have hvEq : v₁.val = v₂.val := by omega
  exact hne (UScalar.eq_of_val_eq hvEq)

/-- Distinct offsets within a single VCPU page give distinct word addresses. -/
theorem VcPlacedA.same_vcpu_ne {Z : XSetsA} {OS Ub : Set U64} {ksb : U64}
    (hP : VcPlacedA Z OS Ub ksb) {v o₁ o₂ : U64} (hv : v ∈ Z.V)
    (ho₁ : o₁.val < 4096) (ho₂ : o₂.val < 4096) (hne : o₁ ≠ o₂) :
    wa v o₁ ≠ wa v o₂ := by
  intro heq
  obtain ⟨_, _, hfit⟩ := hP.al v hv
  have h1 : (wa v o₁).val = v.val + o₁.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (wa v o₂).val = v.val + o₂.val := by
    rw [wa_valP]; exact Nat.mod_eq_of_lt (by omega)
  have hval := congrArg UScalar.val heq
  rw [h1, h2] at hval
  exact hne (UScalar.eq_of_val_eq (by omega))

theorem vcpuRegOffA_val {i : Nat} (hi : i < 64) : (vcpuRegOffA i).val = 64 + 8 * i := by
  change (BitVec.ofNat 64 (64 + 8 * i)).toNat = 64 + 8 * i
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem vcpuRegWA_in_vcPage {V : Set U64} {v : U64} (hv : v ∈ V) {i : Nat} (hi : i < 64) :
    VcPage V (vcpuRegWA v i) := by
  refine ⟨v, hv, vcpuRegOffA i, ?_, ?_, rfl⟩
  · rw [vcpuRegOffA_val hi]; omega
  · rw [vcpuRegOffA_val hi]; omega

theorem vcpuHdr_in_vcPage {V : Set U64} {v o : U64} (hv : v ∈ V) (ho : o.val < 4096)
    (hal : o.val % 8 = 0) : VcPage V (wa v o) :=
  ⟨v, hv, o, ho, hal, rfl⟩

section rel
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **S4 full 70-word VCPU relation `VcpuRelA`** (contract §4.1). Sits beside `VcpuCoreA`
without editing `JointA.lean`. -/
structure VcpuRelA (Z : XSetsA) (OS Ub : Set U64) (s : S) (σ : State Unit) : Prop where
  core : VcpuCoreA (L := L) Z s σ
  owner : ∀ v ∈ Z.V, (L.mem s (wa v 8#u64)).val ≤ 128
  vppi : ∀ v ∈ Z.V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    L.mem s (wa v 16#u64) = (if x.vcpuVppiMasked .vppiEventIRQ_VTimer then 1#u64 else 0#u64)
  runOff : ∀ v ∈ Z.V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    (L.mem s (wa v 32#u64)).bv = x.vcpuExt.runOffset
  runOut : ∀ v ∈ Z.V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    (L.mem s (wa v 40#u64)).bv = x.vcpuExt.runOutMask ∧
    (x.vcpuExt.runOutMask &&& ~~~Fl4SpecA64.smAll = 0)
  regs : ∀ v ∈ Z.V, ∀ x, σ.kheap (specPtr v) = some (.archObj (.vcpu x)) →
    ∀ i < 64, (L.mem s (vcpuRegWA v i)).bv = Fl4SpecA64.fl4VcpuRegGet x i
  bind_v2t : ∀ v ∈ Z.V, ∀ t : U64, L.mem s v = t → t ≠ 0#u64 →
    t ∈ Z.T ∧ L.mem s (wa t 3664#u64) = v
  bind_t2v : ∀ t ∈ Z.T, ∀ v : U64, L.mem s (wa t 3664#u64) = v → v ≠ 0#u64 →
    v ∈ Z.V ∧ L.mem s v = t
  run_v2c : ∀ v ∈ Z.V, ∀ c : U64, L.mem s (wa v 24#u64) = c → c ≠ 0#u64 →
    c ∈ Z.T ∧ L.mem s (runVcpuA c) = v
  run_c2v : ∀ c ∈ Z.T, ∀ v : U64, L.mem s (runVcpuA c) = v → v ≠ 0#u64 →
    v ∈ Z.V ∧ L.mem s (wa v 24#u64) = c
  run_state : ∀ c ∈ Z.T, L.mem s (runVcpuA c) ≠ 0#u64 →
    L.mem s (stA c) = sched.TS_RUNNING_VM
  bind_run_disj : ∀ t ∈ Z.T, L.mem s (wa t 3664#u64) ≠ 0#u64 →
    L.mem s (runVcpuA t) = 0#u64
  idle_no_vcpu : ∀ c ∈ Z.Cs,
    L.mem s (wa (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD)) 3664#u64) = 0#u64 ∧
    L.mem s (runVcpuA (L.mem s (L.nodeAt s c layout.node.IDLE_THREAD))) = 0#u64
  /-- **D7 `VcpuLiveCapA`**: any bound or running VCPU in `Z.V` has a live `.Vcpu` cap in `OS`. -/
  live : ∀ v ∈ Z.V, (L.mem s v ≠ 0#u64 ∨ L.mem s (wa v 24#u64) ≠ 0#u64) →
    ∃ y ∈ OS, capAtA (L.mem s) y = .Vcpu v
  arch : σ.archState.armCurrentVcpu = none
  place : VcPlacedA Z OS Ub (L.ksb s)

end rel

/-! ## Platform premises (`[P]`) and S4 top postcondition (`VcpuTopPostA`, D4) -/

/-- `[P]` Platform agreement for AArch64 VCPU hardware queries (shared with Untyped `ut_freshVcpuA`). -/
structure VcpuPlatAgreeA {A : Type} (ar : machine.Arch A) : Prop where
  midr : ∀ a, ar.vcpu_midr a = ok ⟨Fl4SpecA64.fl4A64Platform.vcpuMidr⟩
  vtr : ∀ a, ar.vcpu_vgic_vtr a = ok ⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩
  gic : ∀ a, ∃ g : U64, ar.vcpu_gic_version a = ok g ∧
    decide (g = 3#u64) = Fl4SpecA64.config_ARM_GIC_V3

/-- `[P]` Pure-arch VCPU/FPU/IRQ operations preserve the hardware root relation `AR · h`. -/
structure VcpuArchKeepsA {A : Type} (ar : machine.Arch A) (AR : A → HwRootA → Prop) : Prop where
  vcpu_flush : ∀ a h vc, AR a h → ar.vcpu_flush a vc ⦃ a' => AR a' h ⦄
  vcpu_flush_state : ∀ a h vc m, AR a h → ar.vcpu_flush_state a vc m ⦃ a' => AR a' h ⦄
  fpu_flush : ∀ a h t, AR a h → ar.fpu_flush a t ⦃ a' => AR a' h ⦄
  fpu_release : ∀ a h t, AR a h → ar.fpu_release a t ⦃ a' => AR a' h ⦄
  mask_irq : ∀ a h irq m, AR a h → ar.mask_irq a irq m ⦃ a' => AR a' h ⦄

section post
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- **D4 `VcpuTopPostA`**: identical to `FrReplyA.ArchTopPostA` on `.Ok`, and relaxes `.Err`'s
`a' = a` to `AR a' Z.hw` so `ARMVCPUInjectIRQ`'s post-`stall_vcpu` `DeleteFirst` composes directly
with S3's `ArchTopPostA`. -/
def VcpuTopPostA (AR : A → HwRootA → Prop) (Z : XSetsA) (OS : Set U64) (m : Fl4SpecA64.McState)
    (calling : Bool) (σ : State Unit)
    (D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × State Unit) × Prop)
    (s : S) : core.result.Result Unit error.Exc × S × A → Prop
  | (.Err e, s', a') => s' = s ∧ AR a' Z.hw ∧ ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'
  | (.Ok (), s', a') => ∃ inv, ((.ok inv, σ) ∈ D.1 ∧ ¬ D.2) ∧ ∃ σ1,
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      ∃ (σ2 : State Unit) (rv : List Fl4SpecA64.Data),
        (.ok rv, σ2) ∈ ((Fl4SpecA64.fl4ArchPerformInvocation (Z := Unit) inv).run σ1).1 ∧
        ((∃ Z' : XSetsA,
            JAtZAX (L := L) AR Z' s' a' σ2 m ∧
            TreeA st OS Z'.G.chains Z'.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z' (L.mem s') σ2)) ∨
         (∃ σ3 : State Unit,
            ((), σ3) ∈ ((do
              Fl4Spec.NonDet.when calling (Fl4SpecA64.replyFromKernel (Z := Unit) σ.curThread (0, rv))
              Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .running) σ2).1 ∧
            JAtZAX (L := L) AR Z s' a' σ3 m ∧
            TreeA st OS Z.G.chains Z.G.par s' ∧
            (CarryA Z (L.mem s) σ → CarryA Z (L.mem s') σ3)))

/-- **D4 embedding**: `ArchTopPostA` embeds into `VcpuTopPostA` with zero edits to `FrReplyA`. -/
theorem ArchTopPostA.to_vcpuTopA {AR : A → HwRootA → Prop} {Z : XSetsA} {OS : Set U64}
    {m : Fl4SpecA64.McState} {calling : Bool} {σ : State Unit}
    {D : Set (Except Fl4SpecA64.SyscallError Fl4SpecA64.Fl4ArchInvocation × State Unit) × Prop}
    {s : S} {a : A} (hAR : AR a Z.hw) :
    ∀ {res}, ArchTopPostA (L := L) AR Z OS m calling σ D s a res →
      VcpuTopPostA (L := L) AR Z OS m calling σ D s res
  | (.Err _, _, _), ⟨hs, ha, e', hD, hEr⟩ => ⟨hs, ha ▸ hAR, e', hD, hEr⟩
  | (.Ok (), _, _), h => h

end post

/-! ## Concrete VCPU helper specs -/

section helpers
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

theorem vcpu_reg_addr_eqA (vc : U64) {i : Nat} (hi : i < 64) :
    vcpu.reg_addr vc ⟨BitVec.ofNat 64 i⟩ = ok (vcpuRegWA vc i) := by
  unfold vcpu.reg_addr vcpu.REGS vcpuRegWA vcpuRegOffA
  simp only [lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [wa_valP, wa_valP, wa_valP, core.num.U64.wrapping_mul_val_eq]
  simp only [U64.size_def, U64.numBits, UScalar.size, UScalarTy.numBits]
  have h64 : (64#u64 : U64).val = 64 := rfl
  have h8 : (8#u64 : U64).val = 8 := rfl
  have hi_val : (⟨BitVec.ofNat 64 i⟩ : U64).val = i := by
    change (BitVec.ofNat 64 i).toNat = i
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hoff : (⟨BitVec.ofNat 64 (64 + 8 * i)⟩ : U64).val = 64 + 8 * i := by
    change (BitVec.ofNat 64 (64 + 8 * i)).toNat = 64 + 8 * i
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h64, h8, hi_val, hoff]
  have hmul : (i * 8) % 2 ^ 64 = 8 * i := by
    rw [Nat.mul_comm]; exact Nat.mod_eq_of_lt (by omega)
  rw [hmul, Nat.mod_add_mod, Nat.add_assoc]

theorem vcpu_reg_get_eqA (s : S) (vc : U64) {i : Nat} (hi : i < 64) :
    vcpu.reg_get st s vc ⟨BitVec.ofNat 64 i⟩ = ok (L.mem s (vcpuRegWA vc i)) := by
  unfold vcpu.reg_get
  rw [vcpu_reg_addr_eqA vc hi, bind_ok, L.read_eq]

theorem vcpu_reg_set_eqA (s : S) (vc : U64) {i : Nat} (hi : i < 64) (val : U64) :
    vcpu.reg_set st s vc ⟨BitVec.ofNat 64 i⟩ val = ok (L.wr s (vcpuRegWA vc i) val) := by
  unfold vcpu.reg_set
  rw [vcpu_reg_addr_eqA vc hi, bind_ok, L.write_eq]

theorem fl4NumLrs_le_16 : Fl4SpecA64.fl4NumLrs ≤ 16 := by
  unfold Fl4SpecA64.fl4NumLrs
  dsimp only
  split_ifs <;> first | omega | exact Nat.min_le_right _ _

theorem vcpu_abi_vgic_vtr_eqA (hP : VcpuPlatAgreeA ar) (a : A) :
    vcpu.abi_vgic_vtr ⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ Fl4SpecA64.fl4GicV3 =
      ok ⟨Fl4SpecA64.abiVgicVtr⟩ := by
  unfold vcpu.abi_vgic_vtr Fl4SpecA64.abiVgicVtr
  dsimp only
  by_cases hz : Fl4SpecA64.fl4A64Platform.vgicVtr = 0
  · have hz' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ : U64) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change Fl4SpecA64.fl4A64Platform.vgicVtr.toNat = 0
      rw [hz]; rfl
    rw [if_pos hz', if_pos hz]; rfl
  · have hz' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ : U64) ≠ 0#u64 := by
      intro h; exact hz (congrArg UScalar.bv h)
    rw [if_neg hz', if_neg hz]
    cases hg : Fl4SpecA64.fl4GicV3
    · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      by_cases hge : (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x3f : Word)) ≥ (16 : Word)
      · have hge' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 63#u64 : U64) ≥ 16#u64 := hge
        rw [if_pos hge', if_pos hge]; rfl
      · have hge' : ¬ ((⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 63#u64 : U64) ≥ 16#u64) := hge
        rw [if_neg hge', if_neg hge]
    · simp only [↓reduceIte, lift, bind_ok]
      by_cases hge : (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x1f : Word)) ≥ (16 : Word)
      · have hge' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 31#u64 : U64) ≥ 16#u64 := hge
        rw [if_pos hge', if_pos hge]; rfl
      · have hge' : ¬ ((⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 31#u64 : U64) ≥ 16#u64) := hge
        rw [if_neg hge', if_neg hge]

theorem vcpu_num_lrs_eqA (hP : VcpuPlatAgreeA ar) (a : A) :
    vcpu.num_lrs ar a = ok ⟨BitVec.ofNat 64 Fl4SpecA64.fl4NumLrs⟩ := by
  unfold vcpu.num_lrs Fl4SpecA64.fl4NumLrs
  rw [hP.vtr a, bind_ok]
  dsimp only
  by_cases hz : Fl4SpecA64.fl4A64Platform.vgicVtr = 0
  · have hz' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ : U64) = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change Fl4SpecA64.fl4A64Platform.vgicVtr.toNat = 0
      rw [hz]; rfl
    rw [if_pos hz', if_pos hz]; rfl
  · have hz' : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ : U64) ≠ 0#u64 := by
      intro h; exact hz (congrArg UScalar.bv h)
    rw [if_neg hz', if_neg hz]
    obtain ⟨g, hga, hgb⟩ := hP.gic a
    rw [hga, bind_ok]
    have hgb' : decide (g = 3#u64) = Fl4SpecA64.fl4GicV3 := hgb
    by_cases hg3 : g = 3#u64
    · have hfl : Fl4SpecA64.fl4GicV3 = true := by rw [← hgb', decide_eq_true hg3]
      simp only [hg3, hfl, ↓reduceIte, lift, bind_ok]
      have hle : (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x1f : Word)).toNat ≤ 31 := by
        rw [BitVec.toNat_and]
        exact Nat.le_trans Nat.and_le_right (by decide)
      have hvalAnd : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 31#u64 : U64).val =
          (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x1f : Word)).toNat := rfl
      have hadd : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 31#u64 : U64) + 1#u64 =
          ok ⟨BitVec.ofNat 64 ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1)⟩ := by
        have hlt : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 31#u64 : U64).val + (1#u64 : U64).val < 2 ^ 64 := by
          rw [hvalAnd]; change _ + 1 < _; omega
        rw [u64_add_ok hlt, hvalAnd]; rfl
      rw [hadd, bind_ok]
      congr 1; apply UScalar.eq_of_val_eq
      unfold core.cmp.impls.OrdU64.min
      split_ifs with hlt16
      · have hlt16' : 16 < ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1) % 2 ^ 64 := by
          simpa [UScalar.lt_equiv, UScalar.val, BitVec.toNat_ofNat] using hlt16
        rw [Nat.mod_eq_of_lt (by omega)] at hlt16'
        change 16 = (BitVec.ofNat 64 (min ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1) 16)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · have hle16' : ¬ (16 < ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1) % 2 ^ 64) := by
          simpa [UScalar.lt_equiv, UScalar.val, BitVec.toNat_ofNat] using hlt16
        rw [Nat.mod_eq_of_lt (by omega)] at hle16'
        change (BitVec.ofNat 64 ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1)).toNat =
          (BitVec.ofNat 64 (min ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x1f).toNat + 1) 16)).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have hfl : Fl4SpecA64.fl4GicV3 = false := by rw [← hgb', decide_eq_false hg3]
      simp only [hg3, hfl, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      have hle : (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x3f : Word)).toNat ≤ 63 := by
        rw [BitVec.toNat_and]
        exact Nat.le_trans Nat.and_le_right (by decide)
      have hvalAnd : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 63#u64 : U64).val =
          (Fl4SpecA64.fl4A64Platform.vgicVtr &&& (0x3f : Word)).toNat := rfl
      have hadd : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 63#u64 : U64) + 1#u64 =
          ok ⟨BitVec.ofNat 64 ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1)⟩ := by
        have hlt : (⟨Fl4SpecA64.fl4A64Platform.vgicVtr⟩ &&& 63#u64 : U64).val + (1#u64 : U64).val < 2 ^ 64 := by
          rw [hvalAnd]; change _ + 1 < _; omega
        rw [u64_add_ok hlt, hvalAnd]; rfl
      rw [hadd, bind_ok]
      congr 1; apply UScalar.eq_of_val_eq
      unfold core.cmp.impls.OrdU64.min
      split_ifs with hlt16
      · have hlt16' : 16 < ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1) % 2 ^ 64 := by
          simpa [UScalar.lt_equiv, UScalar.val, BitVec.toNat_ofNat] using hlt16
        rw [Nat.mod_eq_of_lt (by omega)] at hlt16'
        change 16 = (BitVec.ofNat 64 (min ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1) 16)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · have hle16' : ¬ (16 < ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1) % 2 ^ 64) := by
          simpa [UScalar.lt_equiv, UScalar.val, BitVec.toNat_ofNat] using hlt16
        rw [Nat.mod_eq_of_lt (by omega)] at hle16'
        change (BitVec.ofNat 64 ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1)).toNat =
          (BitVec.ofNat 64 (min ((Fl4SpecA64.fl4A64Platform.vgicVtr &&& 0x3f).toNat + 1) 16)).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- `[S]` Local-core reduction of `smp.remote_tcb_stall`: when `t` and (if `t` is bound to a VCPU
with an active `RUN_CALLER`) that caller both have affinity `L.cpu s`, `remote_tcb_stall` is a no-op. -/
theorem remote_tcb_stall_localA (s : S) (a : A) (t : U64)
    (haff : L.mem s (affA t) = L.cpu s)
    (haffC : ∀ v, L.mem s (wa t 3664#u64) = v → v ≠ 0#u64 →
      ∀ c, L.mem s (wa v 24#u64) = c → c ≠ 0#u64 → L.mem s (affA c) = L.cpu s) :
    smp.remote_tcb_stall st ar s a t = ok (s, a) := by
  unfold smp.remote_tcb_stall
  rw [eq_of_spec_fd (obj.Tcb.affinity.spec s t), bind_ok]
  rw [eq_of_spec_fd (L.cur_cpu_spec s), bind_ok]
  have h1 : (L.mem s (affA t) != L.cpu s) = false := by
    simp [haff]
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold vcpu.bound
  rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
  simp only [bind_ok, lift, L.read_eq]
  change (if (L.mem s (wa t 3664#u64) != 0#u64) then _ else ok (s, a)) = ok (s, a)
  by_cases hv : L.mem s (wa t 3664#u64) = 0#u64
  · simp [hv]
  · have hvb : (L.mem s (wa t 3664#u64) != 0#u64) = true := bne_iff_ne.2 hv
    rw [if_pos hvb]
    simp only [vcpu.RUN_CALLER, lift, L.read_eq, bind_ok]
    change (if (L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) != 0#u64) then _ else ok (s, a)) = ok (s, a)
    by_cases hc : L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) = 0#u64
    · simp [hc]
    · have hcb : (L.mem s (wa (L.mem s (wa t 3664#u64)) 24#u64) != 0#u64) = true := bne_iff_ne.2 hc
      rw [if_pos hcb]
      rw [eq_of_spec_fd (obj.Tcb.affinity.spec s _), bind_ok]
      rw [eq_of_spec_fd (L.cur_cpu_spec s), bind_ok]
      have hca := haffC _ rfl hv _ rfl hc
      simp [hca]

/-- `[S]` + `[P]` Local-core reduction of `vcpu.stall_vcpu`. -/
theorem stall_vcpu_localA {AR : A → HwRootA → Prop} (hAK : VcpuArchKeepsA ar AR)
    {h : HwRootA} {s : S} {a : A} (hAR : AR a h) (vc : U64)
    (hStallT : L.mem s vc ≠ 0#u64 → smp.remote_tcb_stall st ar s a (L.mem s vc) = ok (s, a))
    (hStallC : L.mem s (wa vc 24#u64) ≠ 0#u64 →
      smp.remote_tcb_stall st ar s a (L.mem s (wa vc 24#u64)) = ok (s, a)) :
    vcpu.stall_vcpu st ar s a vc ⦃ r => r.1 = s ∧ AR r.2 h ⦄ := by
  unfold vcpu.stall_vcpu vcpu.TCB vcpu.RUN_CALLER
  simp only [lift, bind_ok, L.read_eq]
  have hwa0 : wa vc 0#u64 = vc := by
    apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
  rw [hwa0]
  have hstep1 : (if (L.mem s vc != 0#u64) then smp.remote_tcb_stall st ar s a (L.mem s vc)
      else ok (s, a)) = ok (s, a) := by
    by_cases ht : L.mem s vc = 0#u64
    · simp [ht]
    · rw [if_pos (bne_iff_ne.2 ht)]; exact hStallT ht
  rw [hstep1, bind_ok]
  change (do
    let (s2, a2) ←
      if (L.mem s (wa vc 24#u64) != 0#u64)
      then smp.remote_tcb_stall st ar s a (L.mem s (wa vc 24#u64))
      else ok (s, a)
    let a3 ← ar.vcpu_flush a2 vc
    ok (s2, a3)) ⦃ r => r.1 = s ∧ AR r.2 h ⦄
  have hstep2 : (if (L.mem s (wa vc 24#u64) != 0#u64) then
      smp.remote_tcb_stall st ar s a (L.mem s (wa vc 24#u64)) else ok (s, a)) = ok (s, a) := by
    by_cases hc : L.mem s (wa vc 24#u64) = 0#u64
    · simp [hc]
    · rw [if_pos (bne_iff_ne.2 hc)]; exact hStallC hc
  rw [hstep2, bind_ok]
  change (do let a3 ← ar.vcpu_flush a vc; ok (s, a3)) ⦃ r => r.1 = s ∧ AR r.2 h ⦄
  refine WP.spec_bind (hAK.vcpu_flush a h vc hAR) ?_
  intro a' ha'
  exact (WP.spec_ok _).2 ⟨rfl, ha'⟩

end helpers

/-! ## `VcpuRelA` framing across VCPU register/header updates and disjoint writes -/

section frame
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem VcPlacedA.disj_node {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S}
    (hP : VcPlacedA Z OS Ub (L.ksb s)) (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    {b c off : U64} (hb : VcPage Z.V b) (hc : c.val < 128) (hoff : off.val < 4288) :
    b ≠ L.nodeAt s c off := by
  intro heq
  apply hP.disj_ks b hb
  rw [heq]
  have hval : (L.nodeAt s c off).val = (L.ksb s).val + 223488 + c.val * 4288 + off.val := by
    have hk := (L.ksb s).hBounds
    have hc' := c.hBounds
    simp only [ksSizeA] at hksFit
    simp [LawfulStore.nodeAt, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq,
      U64.size_def, U64.numBits, UScalar.size] at hk hc' ⊢
    omega
  rw [hval]
  simp only [ksSizeA]
  omega

/-- Helper: writing any word inside `VcPage Z.V` preserves `capAtA` at any slot in `OS` or `IsSlotA`. -/
theorem capAtA_wr_vcPage {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {Z : XSetsA} {OS Ub : Set U64} {s : S}
    (hP : VcPlacedA Z OS Ub (L.ksb s)) {b w y : U64} (hb : VcPage Z.V b)
    (hy : y ∈ OS ∨ IsSlotA Z.th y) :
    capAtA (L.mem (L.wr s b w)) y = capAtA (L.mem s) y := by
  have hba : Aligned b := hP.vcPage_al hb
  have hya : Aligned y := hy.elim (hP.al_os y) (hP.al_slot y)
  have hne : b ≠ y ∧ b ≠ wa y 8#u64 := by
    rcases hy with hy | hy
    · have h := hP.disj_os b hb y hy; exact ⟨h.1, h.2.1⟩
    · exact hP.disj_slots b hb y hy
  unfold capAtA
  rw [mem_wr_neA hba hya hne.1, mem_wr_neA hba (aligned_wa hya 8#u64 (by decide)) hne.2]

/-- Updating VCPU register `i < 64` (with upper 32 bits 0 if `i = vrVgicHcr`) preserves `VcpuRelA`. -/
theorem VcpuRelA.upd_regA {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit}
    (hV : VcpuRelA (L := L) Z OS Ub s σ)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V)
    {x : Fl4SpecA64.Vcpu} (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu x)))
    {i : Nat} (hi : i < 64) (w : U64)
    (hhcr : i = vrVgicHcr → ucast 64 (ucast 32 w.bv) = w.bv) :
    VcpuRelA (L := L) Z OS Ub (L.wr s (vcpuRegWA vc i) w)
      (updKSc σ (specPtr vc) (.archObj (.vcpu (fl4VcpuRegSet i w.bv x)))) := by
  have hbp : VcPage Z.V (vcpuRegWA vc i) := vcpuRegWA_in_vcPage hvc hi
  have hba : Aligned (vcpuRegWA vc i) := hV.place.vcPage_al hbp
  have hreg_ne_hdr : ∀ v ∈ Z.V, ∀ o : U64, o.val < 64 → vcpuRegWA vc i ≠ wa v o := by
    intro v hv o ho
    by_cases heq : v = vc
    · subst heq
      exact hV.place.same_vcpu_ne hv (by rw [vcpuRegOffA_val hi]; omega) (by omega)
        (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hi] at this; omega)
    · exact hV.place.disj_vcpu hvc hv (Ne.symm heq) (by rw [vcpuRegOffA_val hi]; omega) (by omega)
  have hreg_ne_0 : ∀ v ∈ Z.V, vcpuRegWA vc i ≠ v := by
    intro v hv
    have h0 := hreg_ne_hdr v hv 0#u64 (by decide)
    have hwa0 : wa v 0#u64 = v := by
      apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    rwa [hwa0] at h0
  have hreg_ne_tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → vcpuRegWA vc i ≠ wa t o :=
    fun t ht o ho => hV.place.disj_tcb vc hvc t ht (vcpuRegOffA i) o
      (by rw [vcpuRegOffA_val hi]; omega) ho
  have hmeta := fl4VcpuRegSet_pres_metaA i w.bv x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hV.arch, ?_⟩
  · -- core : VcpuCoreA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases heq : v = vc
      · subst heq
        refine ⟨fl4VcpuRegSet i w.bv x, updKSc_same _ _ _, ?_, ?_⟩
        · rw [mem_wr_neA hba (hV.place.vc_al hv) (hreg_ne_0 v hv), hmeta.1]
          obtain ⟨x0, hk0, ht0, _⟩ := hV.core.obj v hv
          rw [hk] at hk0; cases hk0; exact ht0
        · rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hreg_ne_hdr v hv 24#u64 (by decide)),
              hmeta.2.2.1]
          obtain ⟨x0, hk0, _, hr0⟩ := hV.core.obj v hv
          rw [hk] at hk0; cases hk0; exact hr0
      · obtain ⟨xv, hkv, htv, hrv⟩ := hV.core.obj v hv
        have hsp : specPtr v ≠ specPtr vc := fun h => heq (specPtr_inj h)
        refine ⟨xv, by rw [updKSc_other _ hsp]; exact hkv, ?_, ?_⟩
        · rw [mem_wr_neA hba (hV.place.vc_al hv) (hreg_ne_0 v hv)]; exact htv
        · rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hreg_ne_hdr v hv 24#u64 (by decide))]; exact hrv
    · intro p xv hkp
      by_cases heq : p = specPtr vc
      · subst heq; exact ⟨vc, hvc, rfl⟩
      · rw [updKSc_other _ heq] at hkp; exact hV.core.back p xv hkp
    · intro t ht
      obtain ⟨xt, hkt, htv, htr⟩ := hV.core.tcb t ht
      have hne_pt : specPtr t ≠ specPtr vc := by
        intro h; rw [h, hk] at hkt; cases hkt
      refine ⟨xt, by rw [updKSc_other _ hne_pt]; exact hkt, ?_, ?_⟩
      · rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hreg_ne_tcb t ht 3664#u64 (by decide))]; exact htv
      · rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hreg_ne_tcb t ht 3672#u64 (by decide))]; exact htr
    · intro y hy p hcap
      rw [capAtA_wr_vcPage hV.place hbp (Or.inr hy)] at hcap
      exact hV.core.cap y hy p hcap
  · -- owner
    intro v hv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 8#u64 (by decide)) (hreg_ne_hdr v hv 8#u64 (by decide))]
    exact hV.owner v hv
  · -- vppi
    intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 16#u64 (by decide)) (hreg_ne_hdr v hv 16#u64 (by decide))]
    by_cases heq : v = vc
    · subst heq
      rw [updKSc_same] at hkv; cases hkv
      rw [hmeta.2.1]; exact hV.vppi v hv x hk
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      exact hV.vppi v hv xv hkv
  · -- runOff
    intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 32#u64 (by decide)) (hreg_ne_hdr v hv 32#u64 (by decide))]
    by_cases heq : v = vc
    · subst heq
      rw [updKSc_same] at hkv; cases hkv
      rw [hmeta.2.2.2.1]; exact hV.runOff v hv x hk
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      exact hV.runOff v hv xv hkv
  · -- runOut
    intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 40#u64 (by decide)) (hreg_ne_hdr v hv 40#u64 (by decide))]
    by_cases heq : v = vc
    · subst heq
      rw [updKSc_same] at hkv; cases hkv
      rw [hmeta.2.2.2.2.1]; exact hV.runOut v hv x hk
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      exact hV.runOut v hv xv hkv
  · -- regs
    intro v hv xv hkv j hj
    by_cases heq : v = vc
    · subst heq
      rw [updKSc_same] at hkv; cases hkv
      by_cases hji : j = i
      · subst hji
        rw [L.mem_wr_same hba, fl4VcpuRegGet_set_sameA x hi w.bv]
        split_ifs with h35
        · exact (hhcr h35).symm
        · rfl
      · have hne : vcpuRegWA v i ≠ vcpuRegWA v j :=
          hV.place.same_vcpu_ne hv (by rw [vcpuRegOffA_val hi]; omega) (by rw [vcpuRegOffA_val hj]; omega)
            (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hj, vcpuRegOffA_val hi] at this; omega)
        rw [mem_wr_neA hba (hV.place.vcPage_al (vcpuRegWA_in_vcPage hv hj)) hne,
            fl4VcpuRegGet_set_otherA x hi hj hji w.bv]
        exact hV.regs v hv x hk j hj
    · have hne : vcpuRegWA vc i ≠ vcpuRegWA v j :=
        hV.place.disj_vcpu hvc hv (Ne.symm heq) (by rw [vcpuRegOffA_val hi]; omega) (by rw [vcpuRegOffA_val hj]; omega)
      rw [mem_wr_neA hba (hV.place.vcPage_al (vcpuRegWA_in_vcPage hv hj)) hne]
      rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      exact hV.regs v hv xv hkv j hj
  · -- bind_v2t
    intro v hv t ht hne
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hreg_ne_0 v hv)] at ht
    obtain ⟨htT, htv⟩ := hV.bind_v2t v hv t ht hne
    exact ⟨htT, by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t htT) 3664#u64 (by decide)) (hreg_ne_tcb t htT 3664#u64 (by decide))]; exact htv⟩
  · -- bind_t2v
    intro t ht v hv hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hreg_ne_tcb t ht 3664#u64 (by decide))] at hv
    obtain ⟨hvV, hvt⟩ := hV.bind_t2v t ht v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (hV.place.vc_al hvV) (hreg_ne_0 v hvV)]; exact hvt⟩
  · -- run_v2c
    intro v hv c hc hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hreg_ne_hdr v hv 24#u64 (by decide))] at hc
    obtain ⟨hcT, hcv⟩ := hV.run_v2c v hv c hc hne
    exact ⟨hcT, by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hcT) 3672#u64 (by decide)) (hreg_ne_tcb c hcT 3672#u64 (by decide))]; exact hcv⟩
  · -- run_c2v
    intro c hc v hv hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hreg_ne_tcb c hc 3672#u64 (by decide))] at hv
    obtain ⟨hvV, hvc'⟩ := hV.run_c2v c hc v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hvV) 24#u64 (by decide)) (hreg_ne_hdr v hvV 24#u64 (by decide))]; exact hvc'⟩
  · -- run_state
    intro c hc hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hreg_ne_tcb c hc 3672#u64 (by decide))] at hne
    rw [stA_eq_wa, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3328#u64 (by decide)) (hreg_ne_tcb c hc 3328#u64 (by decide))]
    rw [← stA_eq_wa]; exact hV.run_state c hc hne
  · -- bind_run_disj
    intro t ht hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hreg_ne_tcb t ht 3664#u64 (by decide))] at hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hreg_ne_tcb t ht 3672#u64 (by decide))]
    exact hV.bind_run_disj t ht hne
  · -- idle_no_vcpu
    intro c hc
    have hnd : L.nodeAt (L.wr s (vcpuRegWA vc i) w) c layout.node.IDLE_THREAD =
        L.nodeAt s c layout.node.IDLE_THREAD := by
      simp [LawfulStore.nodeAt, L.ksb_wr]
    rw [hnd]
    have hne_nd : vcpuRegWA vc i ≠ L.nodeAt s c layout.node.IDLE_THREAD :=
      hV.place.disj_node hksFit hbp (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
    rw [mem_wr_neA hba (hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)) hne_nd]
    have hit := hIdleT c hc
    obtain ⟨h1, h2⟩ := hV.idle_no_vcpu c hc
    exact ⟨by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3664#u64 (by decide)) (hreg_ne_tcb _ hit 3664#u64 (by decide))]; exact h1,
           by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3672#u64 (by decide)) (hreg_ne_tcb _ hit 3672#u64 (by decide))]; exact h2⟩
  · -- live
    intro v hv hor
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hreg_ne_0 v hv),
        mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hreg_ne_hdr v hv 24#u64 (by decide))] at hor
    obtain ⟨y, hy, hcap⟩ := hV.live v hv hor
    exact ⟨y, hy, by rw [capAtA_wr_vcPage hV.place hbp (Or.inl hy)]; exact hcap⟩
  · -- place
    rw [L.ksb_wr]; exact hV.place

/-- Updating `VPPI_MASKED` (`wa vc 16#u64`) paired with updating `vcpuVppiMasked .vppiEventIRQ_VTimer`
preserves `VcpuRelA`. -/
theorem VcpuRelA.upd_vppiA {Z : XSetsA} {OS Ub : Set U64} {s : S} {σ : State Unit}
    (hV : VcpuRelA (L := L) Z OS Ub s σ)
    (hksFit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64)
    (hCs : ∀ c ∈ Z.Cs, c.val < 128)
    (hIdleT : ∀ c ∈ Z.Cs, L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) ∈ Z.T)
    {vc : U64} (hvc : vc ∈ Z.V)
    {x : Fl4SpecA64.Vcpu} (hk : σ.kheap (specPtr vc) = some (.archObj (.vcpu x)))
    (b : Bool) :
    VcpuRelA (L := L) Z OS Ub (L.wr s (wa vc 16#u64) (if b then 1#u64 else 0#u64))
      (updKSc σ (specPtr vc) (.archObj (.vcpu
        { x with vcpuVppiMasked := Function.update x.vcpuVppiMasked .vppiEventIRQ_VTimer b }))) := by
  have hbp : VcPage Z.V (wa vc 16#u64) := vcpuHdr_in_vcPage hvc (by decide) (by decide)
  have hba : Aligned (wa vc 16#u64) := hV.place.vcPage_al hbp
  have hne_hdr : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o ≠ 16#u64 → wa vc 16#u64 ≠ wa v o := by
    intro v hv o ho hno
    by_cases heq : v = vc
    · subst heq; exact hV.place.same_vcpu_ne hv (by decide) ho hno.symm
    · exact hV.place.disj_vcpu hvc hv (Ne.symm heq) (by decide) ho
  have hne_0 : ∀ v ∈ Z.V, wa vc 16#u64 ≠ v := by
    intro v hv
    have h0 := hne_hdr v hv 0#u64 (by decide) (by decide)
    have hwa0 : wa v 0#u64 = v := by
      apply UScalar.eq_of_val_eq; rw [wa_valP]; simp [UScalar.hBounds]
    rwa [hwa0] at h0
  have hne_tcb : ∀ t ∈ Z.T, ∀ o : U64, o.val < 4096 → wa vc 16#u64 ≠ wa t o :=
    fun t ht o ho => hV.place.disj_tcb vc hvc t ht 16#u64 o (by decide) ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hV.arch, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases heq : v = vc
      · subst heq
        refine ⟨_, updKSc_same _ _ _, ?_, ?_⟩
        · rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_0 v hv)]
          obtain ⟨x0, hk0, ht0, _⟩ := hV.core.obj v hv
          rw [hk] at hk0; cases hk0; exact ht0
        · rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_hdr v hv 24#u64 (by decide) (by decide))]
          obtain ⟨x0, hk0, _, hr0⟩ := hV.core.obj v hv
          rw [hk] at hk0; cases hk0; exact hr0
      · obtain ⟨xv, hkv, htv, hrv⟩ := hV.core.obj v hv
        refine ⟨xv, by rw [updKSc_other _ (fun h => heq (specPtr_inj h))]; exact hkv,
          by rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_0 v hv)]; exact htv,
          by rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_hdr v hv 24#u64 (by decide) (by decide))]; exact hrv⟩
    · intro p xv hkp
      by_cases heq : p = specPtr vc
      · subst heq; exact ⟨vc, hvc, rfl⟩
      · rw [updKSc_other _ heq] at hkp; exact hV.core.back p xv hkp
    · intro t ht
      obtain ⟨xt, hkt, htv, htr⟩ := hV.core.tcb t ht
      have hne_pt : specPtr t ≠ specPtr vc := by intro h; rw [h, hk] at hkt; cases hkt
      exact ⟨xt, by rw [updKSc_other _ hne_pt]; exact hkt,
        by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))]; exact htv,
        by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hne_tcb t ht 3672#u64 (by decide))]; exact htr⟩
    · intro y hy p hcap
      rw [capAtA_wr_vcPage hV.place hbp (Or.inr hy)] at hcap
      exact hV.core.cap y hy p hcap
  · intro v hv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 8#u64 (by decide)) (hne_hdr v hv 8#u64 (by decide) (by decide))]
    exact hV.owner v hv
  · intro v hv xv hkv
    by_cases heq : v = vc
    · subst heq; rw [updKSc_same] at hkv; cases hkv
      rw [L.mem_wr_same hba]; simp
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      have hne : wa vc 16#u64 ≠ wa v 16#u64 :=
        hV.place.disj_vcpu hvc hv (Ne.symm heq) (by decide) (by decide)
      rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 16#u64 (by decide)) hne]
      exact hV.vppi v hv xv hkv
  · intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 32#u64 (by decide)) (hne_hdr v hv 32#u64 (by decide) (by decide))]
    by_cases heq : v = vc
    · subst heq; rw [updKSc_same] at hkv; cases hkv; exact hV.runOff v hv x hk
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv; exact hV.runOff v hv xv hkv
  · intro v hv xv hkv
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 40#u64 (by decide)) (hne_hdr v hv 40#u64 (by decide) (by decide))]
    by_cases heq : v = vc
    · subst heq; rw [updKSc_same] at hkv; cases hkv; exact hV.runOut v hv x hk
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv; exact hV.runOut v hv xv hkv
  · intro v hv xv hkv j hj
    have hne : wa vc 16#u64 ≠ vcpuRegWA v j :=
      hne_hdr v hv (vcpuRegOffA j) (by rw [vcpuRegOffA_val hj]; omega)
        (fun e => by have := congrArg UScalar.val e; rw [vcpuRegOffA_val hj] at this; change 64 + 8 * j = 16 at this; omega)
    rw [mem_wr_neA hba (hV.place.vcPage_al (vcpuRegWA_in_vcPage hv hj)) hne]
    by_cases heq : v = vc
    · subst heq; rw [updKSc_same] at hkv; cases hkv
      exact hV.regs v hv x hk j hj
    · rw [updKSc_other _ (fun h => heq (specPtr_inj h))] at hkv
      exact hV.regs v hv xv hkv j hj
  · intro v hv t ht hne
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_0 v hv)] at ht
    obtain ⟨htT, htv⟩ := hV.bind_v2t v hv t ht hne
    exact ⟨htT, by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t htT) 3664#u64 (by decide)) (hne_tcb t htT 3664#u64 (by decide))]; exact htv⟩
  · intro t ht v hv hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))] at hv
    obtain ⟨hvV, hvt⟩ := hV.bind_t2v t ht v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (hV.place.vc_al hvV) (hne_0 v hvV)]; exact hvt⟩
  · intro v hv c hc hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_hdr v hv 24#u64 (by decide) (by decide))] at hc
    obtain ⟨hcT, hcv⟩ := hV.run_v2c v hv c hc hne
    exact ⟨hcT, by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hcT) 3672#u64 (by decide)) (hne_tcb c hcT 3672#u64 (by decide))]; exact hcv⟩
  · intro c hc v hv hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hne_tcb c hc 3672#u64 (by decide))] at hv
    obtain ⟨hvV, hvc'⟩ := hV.run_c2v c hc v hv hne
    exact ⟨hvV, by rw [mem_wr_neA hba (aligned_wa (hV.place.vc_al hvV) 24#u64 (by decide)) (hne_hdr v hvV 24#u64 (by decide) (by decide))]; exact hvc'⟩
  · intro c hc hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3672#u64 (by decide)) (hne_tcb c hc 3672#u64 (by decide))] at hne
    rw [stA_eq_wa, mem_wr_neA hba (aligned_wa (hV.place.al_t c hc) 3328#u64 (by decide)) (hne_tcb c hc 3328#u64 (by decide))]
    rw [← stA_eq_wa]; exact hV.run_state c hc hne
  · intro t ht hne
    rw [mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3664#u64 (by decide)) (hne_tcb t ht 3664#u64 (by decide))] at hne
    rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t t ht) 3672#u64 (by decide)) (hne_tcb t ht 3672#u64 (by decide))]
    exact hV.bind_run_disj t ht hne
  · intro c hc
    have hnd : L.nodeAt (L.wr s (wa vc 16#u64) (if b then 1#u64 else 0#u64)) c layout.node.IDLE_THREAD =
        L.nodeAt s c layout.node.IDLE_THREAD := by
      simp [LawfulStore.nodeAt, L.ksb_wr]
    rw [hnd]
    have hne_nd : wa vc 16#u64 ≠ L.nodeAt s c layout.node.IDLE_THREAD :=
      hV.place.disj_node hksFit hbp (hCs c hc) (by unfold layout.node.IDLE_THREAD; decide)
    rw [mem_wr_neA hba (hV.place.node_al c layout.node.IDLE_THREAD (by unfold layout.node.IDLE_THREAD; decide)) hne_nd]
    have hit := hIdleT c hc
    obtain ⟨h1, h2⟩ := hV.idle_no_vcpu c hc
    exact ⟨by rw [mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3664#u64 (by decide)) (hne_tcb _ hit 3664#u64 (by decide))]; exact h1,
           by rw [runVcpuA, mem_wr_neA hba (aligned_wa (hV.place.al_t _ hit) 3672#u64 (by decide)) (hne_tcb _ hit 3672#u64 (by decide))]; exact h2⟩
  · intro v hv hor
    rw [mem_wr_neA hba (hV.place.vc_al hv) (hne_0 v hv),
        mem_wr_neA hba (aligned_wa (hV.place.vc_al hv) 24#u64 (by decide)) (hne_hdr v hv 24#u64 (by decide) (by decide))] at hor
    obtain ⟨y, hy, hcap⟩ := hV.live v hv hor
    exact ⟨y, hy, by rw [capAtA_wr_vcPage hV.place hbp (Or.inl hy)]; exact hcap⟩
  · rw [L.ksb_wr]; exact hV.place

end frame

/-! ## Local-core `TS_RUNNING_VM` companion to `NtfnSendA.send_signal_idle_bound_idle` -/

section ntfn_vm
variable {S : Type} {inst : machine.Store S} [L : LawfulStore inst] {A : Type} {ar : machine.Arch A}

/-- **Local-core `TS_RUNNING_VM` companion to `NtfnSendA.send_signal_idle_bound_idle`**
(contract §2.1 & §4.3): when the bound TCB is in `TS_RUNNING_VM` and `remote_tcb_stall` on it
is a local no-op (e.g. via `remote_tcb_stall_localA`), `notification.send_signal` activates the
notification with `badge`, refining `sendSignal` with zero edits to `NtfnSendA.lean`. -/
theorem send_signal_idle_bound_vm_localA {T N : Set U64} (hP : NPlaced T N) (s : S) (a : A)
    (σ : State Unit) (hR : NtfnStateRel N T (L.mem s) σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x))
    (hidle : x.ntfnObj = .idleNtfn)
    {t : ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t)
    (hkt : σ.kheap t = some (.tcb tcb)) (hvm : tcb.tcbState = .ext .runningVM)
    (badge : U64)
    (hstall : ∀ s1,
      s1 = L.wr (L.wr s (epTSA n)
        ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) (nBadgeA n) badge →
      smp.remote_tcb_stall inst ar s1 a (L.mem s (nBoundA n)) = ok (s1, a)) :
    notification.send_signal inst ar s a n badge ⦃ r =>
      r.2 = a ∧ SingleRel (st := inst) N T s σ (Fl4SpecA64.sendSignal (Z := Unit) (specPtr n) badge.bv σ) r.1 ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
  have hbT := hx.bound_mem hb0
  have hy := hR.at_tcb hbT (hbt ▸ hkt)
  have hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = false := by rw [hvm]; rfl
  have hst_vm : L.mem s (stA (L.mem s (nBoundA n))) = sched.TS_RUNNING_VM := by
    apply UScalar.eq_of_val_eq
    have h3 := hy.st
    rw [hvm] at h3
    simpa [tsCode, sched.TS_RUNNING_VM] using h3
  have hns : L.mem s (stA (L.mem s (nBoundA n))) ≠ sched.TS_BLOCKED_ON_RECV := by
    rw [hst_vm]; unfold sched.TS_RUNNING_VM sched.TS_BLOCKED_ON_RECV; decide
  unfold notification.send_signal
  rw [eq_of_spec_fd (obj.Ntfn.state.spec s n), bind_ok]
  have hst_idle : L.epState s n = obj.NTFN_IDLE := stOf_idle hx.obj hidle
  rw [if_pos hst_idle]
  rw [eq_of_spec_fd (obj.Ntfn.bound_tcb.spec s n), bind_ok]
  rw [eq_of_spec_fd (obj.Tcb.is_null.spec (L.mem s (nBoundA n))), bind_ok]
  have hnb : (decide (L.mem s (nBoundA n) = 0#u64)) = false := decide_eq_false hb0
  rw [if_neg (by simp [hnb])]
  rw [eq_of_spec_fd (obj.Tcb.state.spec s (L.mem s (nBoundA n))), bind_ok]
  rw [if_neg hns, if_pos hst_vm]
  unfold vcpu.signal_completes
  rw [bind_ok, if_neg (show ¬ (false = true) by decide)]
  rw [eq_of_spec_fd (notification.set_active.spec s n badge), bind_ok]
  rw [if_neg (by simp [hnb])]
  obtain ⟨hR', hW⟩ := set_active_rel hP hR hn hk hidle badge
  have hst' : L.mem (L.wr (L.wr s (epTSA n)
      ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) (nBadgeA n) badge)
      (stA (L.mem s (nBoundA n))) = sched.TS_RUNNING_VM := by
    have h1 := nwr_wr (L := L) hP (K := 8#u64) hn (by simp) (by simp) s
      ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))
    rw [← epTSA_eq] at h1
    have h2 := nwr_wr (L := L) hP (K := 16#u64) hn (by simp) (by simp)
      (L.wr s (epTSA n) ((L.mem s (epTSA n) &&& ~~~3#u64) ||| (obj.NTFN_ACTIVE &&& 3#u64))) badge
    rw [← nBadgeA_eq] at h2
    rw [((h1.trans h2).tcb _ hbT).1.st, hst_vm]
  rw [eq_of_spec_fd (obj.Tcb.state.spec _ (L.mem s (nBoundA n))), bind_ok]
  rw [if_pos hst']
  unfold notification.kick_guest
  rw [hstall _ rfl, if_neg (by simp [hnb]), WP.spec_ok]
  exact ⟨rfl, _, sendSignal_activate hk hidle (Or.inr ⟨t, tcb, hb, hkt, hrb⟩) badge.bv, hR',
    NtfnStep.ntfn hk rfl rfl, hW⟩

end ntfn_vm

end

end Fl4ProofsA64.P3.Vcpu
