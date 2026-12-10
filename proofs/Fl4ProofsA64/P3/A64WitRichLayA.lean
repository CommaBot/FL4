/-
P3 (aarch64, A64 P7, line `rich`, E0): **the rich boot world `w1r`: layout, memory, heap, typed heap and ghosts.**

`w1r` extends A64-Boot's `w1` and the VS world `w1v` (`P3/A64WitVsLayA`, `A64WitVsStA`) with what the Stage 6/7 end-to-end
witnesses need in one state: a live VCPU `vb` bound to the root TCB, a second thread `tv` in `TS_RUNNING_VM` with a run
link to a second VCPU `vr`, and a device Untyped. Together with `w1v`'s Stage-2 root, high window, Stage-2 table, unmapped
page table and 2 MiB frame this is one world. (`PPTR_BASE = P = 0xffff_8000_0000_0000`; all offsets are from `P`.)

**Layout** (no overlap; `lay_*` below):
* `w1` (kept): kernel-state block `P + 2^30`, idle area `P + 2^31`, root-server block `P + 2^40`, RAM untyped `P + 2^41`,
  image `P + 2^42`;
* `w1v` (kept): block `NB = P + 2^43`: Stage-2 root `NB` (8 KiB), high window `NB + 0x2000` (level 0; level 1 at
  `+0x3000`), Stage-2 table `NB + 0x4000`, unmapped page table `NB + 0x5000`, end `NB + 0x6000`; the 2 MiB frame `FR` at
  `NB + 2^21`;
* **new**, block `NX = NB + 2^23` (4 KiB-aligned, 2 MiB-aligned, `≥ FR`'s end + 4 MiB): `tv` TCB `NX`, VCPU `vr` `NX + 0x1000`,
  VCPU `vb` `NX + 0x2000`, `NX + 0x3000` reserved for an SC of `tv` (not instantiated: Wave-3 `E4`), end `NX + 0x4000`;
* **device Untyped**: a cap only (no heap object), pointer `P + 0x0900_0000` (physical `0x0900_0000`, the PL011), `2^12`
  bytes, free index 0, device; below the kernel-state block, off every record region;
* **ASIDs** (unchanged from `w1v`): ASID table entry 0 = the root pool `PLb`; pool entries 1 = the VSpace root (IT_ASID),
  2 = the Stage-2 root (tag 1), 3 = the high window (tag 2). The new objects take no ASID.
* **root CNode slots** (`nc` cores): `16 + nc …` as `w1`; `53 + nc … 57 + nc` the five `w1v` caps (Ept, high window, mapped
  Stage-2 table, unmapped page table, `Large` frame); **new** `58 + nc`: `Vcpu vb`, `59 + nc`: `Vcpu vr`; `60 + nc`, `61 + nc`
  stay `Null` (the DeriveSubframe window `60 + nc`, count 2); **new** `62 + nc`: `Thread tv` (`LiveNamed`); **new** `63 + nc`: the device Untyped. Each new
  slot is written as `write_slot` leaves one (`PREV = 0`, `NEXT = REVOCABLE | FIRST_BADGED`). `tv`'s seven TCB cap slots
  are `Null` (words `0`).
* **bound / run links**: root TCB `+3664 = vb`, `RUN_VCPU(+3672) = 0`; `vb +0 = root`; `tv +3664 = 0`, `RUN_VCPU(tv) = vr`,
  `tv STATE (+3328) = TS_RUNNING_VM = 8`; `vr +24 (RUN_CALLER) = tv`, `vr +0 = 0`. So `VcpuRelA.bind_run_disj` holds
  (per thread: bound ⇒ no run link; the root is bound, `tv` runs).

**What is here.** Addresses and the `lay_*` apartness facts; the word function `richFM` over `w1vFM`; the state `richS`
(and its post-`schedule` form `richWS`, `witM`'s nine words on top); the spec heap `richKA` (root CNode contents `richCsA`
with every new cap, the root TCB bound to `vb`, `tv`, `vr`, `vb`), the spec state `richSA` / `richWSA`, `richMA`, the
P1 heap `richH`, the typed heap `richThA`, the slots `richOS`, the ghosts `richG` / `richZA` / `richWZA`; word readings
and `capR_split` (every slot of `richOS` reads its `w1v` cap, or is one of four new slots, or is a `Null` slot of `tv`).
No record field is proved here (`P3/A64WitRichRecA` is the skeleton). Hypotheses: `BootLay1`. Named premises: none.
New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.A64WitVsExtA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## Addresses -/

/-- The new block `NX = P + 2^43 + 2^23`: the second thread `tv`. -/
scoped notation "TVn" => (18446612132322607104 : Nat)
/-- The VCPU `vr` (`tv`'s run link), `NX + 0x1000`. -/
scoped notation "VRn" => (18446612132322611200 : Nat)
/-- The VCPU `vb` (bound to the root TCB), `NX + 0x2000`. -/
scoped notation "VBn" => (18446612132322615296 : Nat)
/-- Reserved (an SC of `tv`, not instantiated), `NX + 0x3000`. -/
scoped notation "SVn" => (18446612132322619392 : Nat)
/-- The end of the new block. -/
scoped notation "NXn" => (18446612132322623488 : Nat)
/-- The device Untyped's pointer: `P + 0x0900_0000`. -/
scoped notation "DVn" => (18446603336372191232 : Nat)
/-- The root CNode slot `58 + nc`: `Vcpu vb` (then `59 + nc`: `Vcpu vr`). -/
scoped notation:max "vcLo " nc:max => (18446604435732824064 + 32 * (58 + nc) : Nat)
/-- The root CNode slot `62 + nc`: `Thread tv`. -/
scoped notation:max "tsLo " nc:max => (18446604435732824064 + 32 * (62 + nc) : Nat)
/-- The root CNode slot `63 + nc`: the device Untyped. -/
scoped notation:max "dvLo " nc:max => (18446604435732824064 + 32 * (63 + nc) : Nat)

theorem vTV : (bwv TVn).val = TVn := bwv_val (by norm_num)
theorem vVR : (bwv VRn).val = VRn := bwv_val (by norm_num)
theorem vVB : (bwv VBn).val = VBn := bwv_val (by norm_num)
theorem vDV : (bwv DVn).val = DVn := bwv_val (by norm_num)

/-- **The layout of `w1r`**: the new objects are apart from every `w1` / `w1v` region (the kernel-state block and the idle
area are `w1`'s concrete `KB` / `IB`, `nc = 1`). -/
theorem lay_new :
    NEn + 0 ≤ TVn ∧ FRn + 2 ^ 21 + 4194304 ≤ TVn ∧ TVn + 4096 ≤ VRn ∧ VRn + 4096 ≤ VBn ∧ VBn + 4096 ≤ SVn ∧
      SVn + 4096 ≤ NXn ∧ NXn < PPn + 2 ^ 44 ∧ TVn % 4096 = 0 ∧ VRn % 4096 = 0 ∧ VBn % 4096 = 0 ∧
      DVn + 4096 ≤ 18446603337294938112 ∧ DVn % 4096 = 0 ∧ PPn ≤ DVn ∧ DVn + 4096 ≤ PPn + 2 ^ 44 := by
  norm_num

/-! ## The new caps and their words -/

/-- The new VCPU caps: slot `58 + nc` `Vcpu vb`, slot `59 + nc` `Vcpu vr`. -/
def vcC (k : Nat) : capability.Cap := .Vcpu (if k = 0 then bwv VBn else bwv VRn)
/-- The device Untyped cap: `2^12` bytes at the PL011, free index 0, device. -/
def devC : capability.Cap := .Untyped (bwv DVn) 12#u64 0#u64 true

/-- The `Thread tv` cap (slot `62 + nc`; `LiveNamed` for the running VM thread). -/
def tvC : capability.Cap := .Thread (bwv TVn)

/-- A cap's first / second encoded word. -/
def encW0 (c : capability.Cap) : U64 := ⟨(CapRt.encodeF c).1⟩
def encW1 (c : capability.Cap) : U64 := ⟨(CapRt.encodeF c).2⟩

/-- Byte `d < 64` of the two VCPU slots (`PREV` 0, `NEXT` the `write_slot` flags). -/
def vcSlotW (d : Nat) : U64 :=
  if d % 32 = 0 then encW0 (vcC (d / 32)) else if d % 32 = 8 then encW1 (vcC (d / 32))
  else if d % 32 = 24 then bwv (3 * P48n) else 0#u64

/-- Byte `d < 32` of the device slot. -/
def devSlotW (d : Nat) : U64 :=
  if d = 0 then encW0 devC else if d = 8 then encW1 devC else if d = 24 then bwv (3 * P48n) else 0#u64

/-- Byte `d < 32` of the `Thread tv` slot. -/
def tsSlotW (d : Nat) : U64 :=
  if d = 0 then encW0 tvC else if d = 8 then encW1 tvC else if d = 24 then bwv (3 * P48n) else 0#u64

theorem canon_of {n : Nat} (h : n < 2 ^ 64) (hc : ∀ j, 47 ≤ j → j < 64 → n.testBit j = true) :
    CapRt.Canonical (bwv n) := by
  right
  intro j hj h47
  have hv : (bwv n : U64).bv.toNat = n := bwv_val h
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  exact hc j h47 hj

theorem canon_vb : CapRt.Canonical (bwv VBn) := by
  right
  intro j hj h
  have hv : (bwv VBn : U64).bv.toNat = VBn := vVB
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

theorem canon_vr : CapRt.Canonical (bwv VRn) := by
  right
  intro j hj h
  have hv : (bwv VRn : U64).bv.toNat = VRn := vVR
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

theorem canon_dv : CapRt.Canonical (bwv DVn) := by
  right
  intro j hj h
  have hv : (bwv DVn : U64).bv.toNat = DVn := vDV
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

theorem canon_tv : CapRt.Canonical (bwv TVn) := by
  right
  intro j hj h
  have hv : (bwv TVn : U64).bv.toNat = TVn := vTV
  rw [BitVec.getElem_eq_testBit_toNat, hv]
  interval_cases j <;> decide

theorem tvC_wf : CapRt.EncWf tvC := by
  unfold tvC CapRt.EncWf
  exact canon_tv

theorem tvC_dec : CapRt.decodeF (encW0 tvC).bv (encW1 tvC).bv = tvC :=
  CapRt.decodeF_encodeF _ tvC_wf

theorem vcC_wf (k : Nat) : CapRt.EncWf (vcC k) := by
  unfold vcC CapRt.EncWf
  split_ifs
  · exact canon_vb
  · exact canon_vr

theorem devC_wf : CapRt.EncWf devC := by
  unfold devC CapRt.EncWf
  exact ⟨canon_dv, by decide⟩

theorem vcC_dec (k : Nat) : CapRt.decodeF (encW0 (vcC k)).bv (encW1 (vcC k)).bv = vcC k :=
  CapRt.decodeF_encodeF _ (vcC_wf k)

theorem devC_dec : CapRt.decodeF (encW0 devC).bv (encW1 devC).bv = devC :=
  CapRt.decodeF_encodeF _ devC_wf

/-! ## The new spec objects -/

/-- `vr`: unbound, run caller `tv`, offset and out-mask `0`. -/
def vcpuRA : Fl4SpecA64.Vcpu :=
  { (default : Fl4SpecA64.Vcpu) with
    vcpuTcb := none
    vcpuVppiMasked := fun _ => false
    vcpuExt := { Fl4SpecA64.ExtVcpu.blank with runCaller := some (specPtr (bwv TVn)) } }

/-- `vb`: bound to the root TCB, no run caller. -/
def vcpuBA : Fl4SpecA64.Vcpu :=
  { (default : Fl4SpecA64.Vcpu) with
    vcpuTcb := some (specPtr (bwv RTb))
    vcpuVppiMasked := fun _ => false
    vcpuExt := Fl4SpecA64.ExtVcpu.blank }

/-- **`tv`**: `runningVM` with the run link `vr`, no VCPU bound, no SC, no caps, registers zero. -/
def tcbVmA : Fl4SpecA64.Tcb :=
  { Fl4SpecA64.defaultTcb 0 with
    tcbState := .ext .runningVM
    tcbMcpriority := 255#8
    tcbPriority := 255#8
    tcbArch := { (Fl4SpecA64.defaultTcb 0).tcbArch with
      tcbContext := { (Fl4SpecA64.defaultTcb 0).tcbArch.tcbContext with userRegs := fun _ => 0 } }
    tcbExt := { (Fl4SpecA64.defaultTcb 0).tcbExt with tcbRunVcpu := some (specPtr (bwv VRn)) } }

/-- **The root TCB bound to `vb`.** -/
def rootTcbBA : Fl4SpecA64.Tcb :=
  { rootTcbA with tcbArch := { rootTcbA.tcbArch with tcbVcpu := some (specPtr (bwv VBn)) } }

/-! ## The memory -/

/-- `tv`'s word `o`: `STATE = TS_RUNNING_VM`, `RUN_VCPU = vr`, `PRIO = MCP = 255`; every other word `0`. -/
def tvW (o : Nat) : U64 :=
  if o = 3328 then 8#u64 else if o = 3672 then bwv VRn else if o = 3440 ∨ o = 3448 then 255#u64 else 0#u64

/-- `vr`'s word `o`: `RUN_CALLER = tv`; the register words are the spec VCPU's. -/
def vrW (o : Nat) : U64 :=
  if o = 24 then bwv TVn else if 64 ≤ o ∧ o < 576 ∧ o % 8 = 0 then ⟨Fl4SpecA64.fl4VcpuRegGet vcpuRA ((o - 64) / 8)⟩
  else 0#u64

/-- `vb`'s word `o`: `TCB = root`; the register words are the spec VCPU's. -/
def vbW (o : Nat) : U64 :=
  if o = 0 then bwv RTb else if 64 ≤ o ∧ o < 576 ∧ o % 8 = 0 then ⟨Fl4SpecA64.fl4VcpuRegGet vcpuBA ((o - 64) / 8)⟩
  else 0#u64

/-- **`w1r`'s memory** over `w1vFM` (module docstring). -/
def richFM (nc : Nat) (mem : U64 → U64) (b : U64) : U64 :=
  if vcLo nc ≤ b.val ∧ b.val < vcLo nc + 64 then vcSlotW (b.val - vcLo nc)
  else if tsLo nc ≤ b.val ∧ b.val < tsLo nc + 32 then tsSlotW (b.val - tsLo nc)
  else if dvLo nc ≤ b.val ∧ b.val < dvLo nc + 32 then devSlotW (b.val - dvLo nc)
  else if TVn ≤ b.val ∧ b.val < TVn + 4096 then tvW (b.val - TVn)
  else if VRn ≤ b.val ∧ b.val < VRn + 4096 then vrW (b.val - VRn)
  else if VBn ≤ b.val ∧ b.val < VBn + 4096 then vbW (b.val - VBn)
  else if b.val = RTb + 3664 then bwv VBn
  else w1vFM nc mem b

/-- **The state `w1r`** (before `schedule`). -/
def richS (kb ib : U64) (nc : Nat) (r now mt sl : U64) (uw : U64 → U64) : BS :=
  BS.of (richFM nc (w1M kb ib nc r now mt sl uw)) kb 0#u64

section rd
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} {mem : U64 → U64}

/-- A word off every new range is `w1v`'s. -/
theorem richFM_keep {b : U64} (h1 : b.val < vcLo nc ∨ vcLo nc + 64 ≤ b.val)
    (h2 : b.val < tsLo nc ∨ dvLo nc + 32 ≤ b.val) (h3 : b.val < TVn ∨ TVn + 4096 ≤ b.val)
    (h4 : b.val < VRn ∨ VRn + 4096 ≤ b.val) (h5 : b.val < VBn ∨ VBn + 4096 ≤ b.val) (h6 : b.val ≠ RTb + 3664) :
    richFM nc mem b = w1vFM nc mem b := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg h6]

theorem richFM_vc {b : U64} {d : Nat} (hd : d < 64) (hb : b.val = vcLo nc + d) :
    richFM nc mem b = vcSlotW d := by
  unfold richFM
  rw [if_pos (by omega), show b.val - vcLo nc = d by omega]

theorem richFM_dv {b : U64} {d : Nat} (hd : d < 32) (hb : b.val = dvLo nc + d) :
    richFM nc mem b = devSlotW d := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show b.val - dvLo nc = d by omega]

theorem richFM_ts {b : U64} {d : Nat} (hd : d < 32) (hb : b.val = tsLo nc + d) :
    richFM nc mem b = tsSlotW d := by
  unfold richFM
  rw [if_neg (by omega), if_pos (by omega), show b.val - tsLo nc = d by omega]

theorem richFM_tv {b : U64} {o : Nat} (hnc : nc ≤ 128) (ho : o < 4096) (hb : b.val = TVn + o) : richFM nc mem b = tvW o := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show b.val - TVn = o by omega]

theorem richFM_vr {b : U64} {o : Nat} (hnc : nc ≤ 128) (ho : o < 4096) (hb : b.val = VRn + o) : richFM nc mem b = vrW o := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show b.val - VRn = o by omega]

theorem richFM_vb {b : U64} {o : Nat} (hnc : nc ≤ 128) (ho : o < 4096) (hb : b.val = VBn + o) : richFM nc mem b = vbW o := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), show b.val - VBn = o by omega]

theorem richFM_rt {b : U64} (hnc : nc ≤ 128) (hb : b.val = RTb + 3664) : richFM nc mem b = bwv VBn := by
  unfold richFM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hb]

end rd

end

end Fl4ProofsA64.P3.Wit
