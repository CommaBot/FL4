/-
P2 (aarch64, A64-Boot gen 4, item 2): **the A64 top's per-slot layout and entry records at the boot witnesses** `w0`
(`BootWit` / `BootEpA`) and `w1` (`BootW1` / `BootEpB`), at the boot layouts `K0 = bootK …` and `K1 = w1K …`.

* **`bootIx H Cs OS Ub x`**: an `ARMVCPURun` index (`VxArgA`) whose P1 sets are the heap `H`'s (`T = H.tcbs`,
  `Sg = H.frame`, `Scs = Ac = H.scs`, `Nt = H.ntfns`, `Z = H.scBits`, …), slots `OS`, user frames `Ub`, no VCPU, and
  `x`'s run arguments (locks, `vc`, exit words).
* **`LayVb`** [J] (`VtPremVB.lv`, `VxPremVB'.lv`, `VrePremVB.lv`): **`boot_layVb`** (`w0`), **`w1_layVb`** (`w1`), the
  typing state the boot state itself (the `EpochA` tuple's, without the memory link).
* **`VBase`** (the `ARMVCPURun` paths' shared entry record): **`boot_vBase`**, **`w1_vBase`** at the boot state, core 0
  (current thread idle₀, current SC its idle SC, no timer armed: `TIMER_MIN` = 0).
* **`VtEntB`** (the VM-timer slot's entry record: `VBase` + `hub` [P]): **`boot_vtEntB`**, **`w1_vtEntB`** (idle₀'s
  `VCPU` word is zero).
* **`GateEpA … EpochA`** (the VM-timer slot's epoch conjunct): **`boot_gateEp`**, **`w1_gateEp`** (the epoch memory
  the state's own).
* **`VtEntA`** (all of it: `VrePre.ntw`, `sl`, `ly`, `aff`, `iqV`, `nfar`) by X's **`VtEntB.toA`** from the three
  above: **`boot_vtEntA`**, **`w1_vtEntA`**; so `VrePre` (the VM-entry-ready slot's) too.
* **`VxPre`** at `vc = 0` (the exit slot's entry record: `vcg` [P] by idle₀'s `RUN_VCPU` = 0, `lkv` [P] / `vcK` [J]
  vacuous, `vof` [J] by the layout's `vcpuOf` reading the state's memory): **`boot_vxPre`**, **`w1_vxPre`**.

Every field closes at the boot state itself; none needs a serial-step fact (`Fl4StepVA.ser` is what carries these
records past boot). Named premises: none. Case facts: none new. New module; no existing statement changed.
-/
import Fl4ProofsA64.P2.BootEpB
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.BootVt
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
open Fl4ProofsA64.P2.BootEp Fl4ProofsA64.P2.BootEpB
open Fl4ProofsA64.P2.S1b (EntryInvA PlaceA UbA layoutVA vxLay_Ub)
open Fl4ProofsA64.P2.E2EVA (EpochA LayVb GateEpA VxArgA)
open Fl4ProofsA64.P2.PathObl (VBase VtEntB VtEntA VxPre)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV vmapV)

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- **The boot `ARMVCPURun` index** (module docstring). -/
abbrev bootIx (H : Heap) (Cs OS Ub : Set U64) (x : VxArgA BS) : VxArgA BS :=
  { x with
    T := H.tcbs, Cs := Cs, Ω := H.omega, Sg := H.frame, Rp := H.replies, Scs := H.scs, Nt := H.ntfns,
    Ac := H.scs, OS := OS, Vc := ∅, Ub := Ub, H := H, Z := H.scBits }

theorem bwv0 : bwv ((0#u64 : U64).val) = 0#u64 := UScalar.eq_of_val_eq (by rw [bwv_val (by simp)])

/-! ## `w0` -/

section w0
variable {kb ib r now mt : U64} {nc : Nat} (P : BootLay kb ib nc)
include P

set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H0" => bootH kb ib nc

/-- **`LayVb` at `w0`.** -/
theorem boot_layVb (x : VxArgA BS) : LayVb bst (bootIx H0 (bootCs nc) (bootOS kb ib nc) ∅ x) (bootK kb ib nc r now mt) :=
  ⟨S0, ∅, (H0).scs, ∅, ∅, fun _ => 0, nc, (S0).m, rfl, boot_entryInvA (r := r) (now := now) (mt := mt) P _,
    boot_placeA (r := r) (now := now) (mt := mt) P, boot_ubA (r := r) (now := now) (mt := mt) P,
    fun _ => Iff.rfl, P.nc128, rfl, rfl, rfl, rfl, rfl⟩

/-- idle₀ is the current thread. -/
theorem b0_cur : bL.curW S0 = bwv (ib.val + (0#u64 : U64).val * 8192) := by
  show bL.mem S0 (bL.nodeAt S0 0#u64 layout.node.CUR_THREAD) = _
  exact node_t P (zero_cs P) curth0 (Or.inl rfl)

/-- idle₀'s `AFFINITY` is core 0. -/
theorem b0_aff : bL.mem S0 (affA (bL.curW S0)) = 0#u64 := by
  obtain ⟨c, -, e, h⟩ := tw (r := r) (now := now) (mt := mt) P (cur_mem P) (K := 3520#u64) (k := 3520) (by simp)
    (by omega)
  rw [b0_cur P, idT_v P (zero_cv P)] at e
  have hc : c = (0#u64 : U64).val := by rw [w0c] at e ⊢; omega
  refine h.trans ?_
  subst hc
  exact (by simp [tcbW] : tcbW ib (0#u64 : U64).val 3520 = bwv ((0#u64 : U64).val)).trans bwv0

/-- No timer armed on core 0 (`TIMER_MIN` = 0). -/
theorem b0_tm : bL.mem S0 (bL.nodeAt S0 0#u64 layout.node.TIMER_MIN) = 0#u64 :=
  nz P (zero_cs P) (k := 112) (by simp) (by omega) (by unfold NZ; decide)

/-- **`VBase` at `w0`** (core 0). -/
theorem boot_vBase : VBase bst (bootK kb ib nc r now mt) (H0).tcbs (bootCs nc) (H0).omega H0 (H0).frame
    (H0).replies (H0).scs (H0).ntfns (H0).scBits (H0).scs S0 where
  bxi := boot_bxi P
  lay := vxLay_Ub (s := S0) (boot_entryInvA P (fun _ => 0))
    (boot_placeA P) (boot_ubA P) (fun _ => Iff.rfl) P.nc128 _
  kb := BS.of_kb (bootM kb ib nc r now mt) kb 0#u64
  nc := zero_cv P
  hT := fun _ h => h
  curAff := b0_aff P
  csc := by rw [csc_v P]; exact idS_mem P (zero_cv P)
  hSc := fun c ⟨z, hz⟩ => by show bootH kb ib nc c = _; rw [Heap.scBits_eq hz]; exact hz
  cscCore := by rw [csc_v P]; exact (scCore_v P (zero_cv P)).trans bwv0
  tmc := fun h => absurd (b0_tm P) h

set_option maxRecDepth 20000 in
/-- **`VtEntB` at `w0`**: idle₀ has no bound VCPU. -/
theorem boot_vtEntB (irq : U64) : VtEntB bst (bootK kb ib nc r now mt) (H0).tcbs (bootCs nc) (H0).omega H0
    (H0).frame (H0).replies (H0).scs (H0).ntfns (H0).scBits (H0).scs irq S0 :=
  ⟨boot_vBase P, (boot_vcW P _ (cur_mem P)).1⟩

/-- **`GateEpA … EpochA` at `w0`** (the epoch memory is the state's). -/
theorem boot_gateEp : GateEpA bst vmapV (EpochA bst) (bootK kb ib nc r now mt) S0 :=
  ⟨(S0).m, boot_epochA P, fun _ _ _ _ => rfl⟩

/-- **`VtEntA` at `w0`** (X's `VtEntB.toA`). -/
theorem boot_vtEntA (irq : U64) (x : VxArgA BS) : VtEntA bst (bootK kb ib nc r now mt) (H0).tcbs (bootCs nc)
    (H0).omega H0 (H0).frame (H0).replies (H0).scs (H0).ntfns (H0).scBits (H0).scs irq S0 :=
  (boot_vtEntB P irq).toA (boot_rok P).1 (boot_layVb P x) (boot_gateEp P)

/-- **`VxPre` at `w0`**, `vc = 0` (idle₀'s `RUN_VCPU`), any locks. -/
theorem boot_vxPre (Locks : BS → U64 → Prop) : VxPre bst (bootK kb ib nc r now mt) (H0).tcbs (bootCs nc)
    (H0).omega H0 (H0).frame (H0).replies (H0).scs (H0).ntfns (H0).scBits (H0).scs Locks 0#u64 S0 where
  toVBase := boot_vBase P
  vcg := (boot_vcW P _ (cur_mem P)).2.symm
  lkv := fun h => absurd rfl h
  vcK := fun h => absurd rfl h
  vof := fun _ _ => rfl

end w0

/-! ## `w1` -/

section w1
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64} (P : BootLay1 kb ib nc)
include P

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H1" => w1H kb ib nc

/-- **`LayVb` at `w1`.** -/
theorem w1_layVb (x : VxArgA BS) :
    LayVb bst (bootIx H1 (bootCs nc) (w1OS kb ib nc) w1Ub x) (w1K kb ib nc r now mt sl uw) :=
  ⟨S1, w1U, (H1).scs, w1Pp kb ib nc r now mt sl uw, w1Tb, w1Lv, nc, (S1).m, rfl,
    w1_entryInvA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
    w1_placeA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P,
    w1_ubA (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P, fun _ => Iff.rfl, P.w0.nc128, rfl, rfl, rfl, rfl, rfl⟩

/-- The current SC is idle₀'s SC. -/
theorem w1_cscI : bL.cscW S1 ∈ (bootH kb ib nc).scs := by
  rw [csc1 P, csc_v P.w0]; exact idS_mem P.w0 (zero_cv P.w0)

/-- **`VBase` at `w1`** (core 0: idle₀ current, the action the root TCB). -/
theorem w1_vBase : VBase bst (w1K kb ib nc r now mt sl uw) (H1).tcbs (bootCs nc) (H1).omega H1 (H1).frame
    (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs S1 where
  bxi := w1_bxi P
  lay := vxLay_Ub (s := S1) (w1_entryInvA P) (w1_placeA P) (w1_ubA P) (fun _ => Iff.rfl) P.w0.nc128 _
  kb := rfl
  nc := zero_cv P.w0
  hT := fun _ h => h
  curAff := by
    rw [cur1 P]
    exact (w1_tI P (cur_mem P.w0) (K := 3520#u64) (by simp) (fun _ => by simp)).trans (b0_aff P.w0)
  csc := (w1_idleS P (w1_cscI P)).1
  hSc := fun c ⟨z, hz⟩ => by show w1H kb ib nc c = _; rw [Heap.scBits_eq hz]; exact hz
  cscCore := by
    refine (w1_sI P (w1_cscI P) (K := layout.sc.CORE) (by simp [layout.sc.CORE])).trans ?_
    show bL.mem S0 (scCoreA (bL.cscW S1)) = 0#u64
    rw [csc1 P, csc_v P.w0]; exact (scCore_v P.w0 (zero_cv P.w0)).trans bwv0
  tmc := fun h => absurd ((w1_node P (c := 0#u64) (K := layout.node.TIMER_MIN) (by rw [w0c]; exact P.w0.nc0)
    (by simp) (by simp)).trans (b0_tm P.w0)) h

/-- **`VtEntB` at `w1`**: idle₀ has no bound VCPU. -/
theorem w1_vtEntB (irq : U64) : VtEntB bst (w1K kb ib nc r now mt sl uw) (H1).tcbs (bootCs nc) (H1).omega H1
    (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs irq S1 :=
  ⟨w1_vBase P, m1_vc P (cur1_mem P)⟩

/-- **`GateEpA … EpochA` at `w1`** (the epoch memory is the state's). -/
theorem w1_gateEp : GateEpA bst vmapV (EpochA bst) (w1K kb ib nc r now mt sl uw) S1 :=
  ⟨(S1).m, w1_epochA P, fun _ _ _ _ => rfl⟩

/-- **`VtEntA` at `w1`** (X's `VtEntB.toA`). -/
theorem w1_vtEntA (irq : U64) (x : VxArgA BS) : VtEntA bst (w1K kb ib nc r now mt sl uw) (H1).tcbs (bootCs nc)
    (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs irq S1 :=
  (w1_vtEntB P irq).toA (w1_rok P).1 (w1_layVb P x) (w1_gateEp P)

/-- **`VxPre` at `w1`**, `vc = 0` (idle₀'s `RUN_VCPU`), any locks. -/
theorem w1_vxPre (Locks : BS → U64 → Prop) : VxPre bst (w1K kb ib nc r now mt sl uw) (H1).tcbs (bootCs nc)
    (H1).omega H1 (H1).frame (H1).replies (H1).scs (H1).ntfns (H1).scBits (H1).scs Locks 0#u64 S1 where
  toVBase := w1_vBase P
  vcg := (m1_run P (cur1_mem P)).symm
  lkv := fun h => absurd rfl h
  vcK := fun h => absurd rfl h
  vof := fun _ _ => rfl

end w1

end

end Fl4ProofsA64.P2.BootVt
