/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 2): **a concrete `runningVM` + run-link world, at the VCPU slices.**

The world R: a store `sV` (`bst`, a word function), a spec state `σV`, and the ghosts `ZV`, with one thread `t` (`TS_RUNNING_VM`,
`RUN_VCPU = vc`), one VCPU `vc` (`RUN_CALLER = t`, unbound), one CNode `cn` whose slot 0 holds the `Vcpu vc` cap
(`VcpuRelA.live`). All addresses are in the canonical kernel window. This is the *slice* world of `witvs` (`w1v`): it is not
the `w1` boot world and it does not satisfy the whole record (`JStage3A`); `ZV.Cs = ∅`, `ZV.C = ∅`.

* `vmR_placed : VcPlacedA`, `vmR_core : VcpuCoreA`, `vmR_rel : VcpuRelA`, `vmR_sact : SActVmA σV`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64Wit3TopA
import Fl4ProofsA64.P3.VcpuRelA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.Vm
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## The addresses -/

def tN : Nat := 18446603336221196288 + 536870912
def vcN : Nat := 18446603336221196288 + 1073741824
def cnN : Nat := 18446603336221196288 + 1610612736
def kbN : Nat := 18446603336221196288 + 68719476736

def tV : U64 := bwv tN
def vcV : U64 := bwv vcN
def cnV : U64 := bwv cnN
def kbV : U64 := bwv kbN

theorem tV_val : tV.val = tN := bwv_val (by unfold tN; norm_num)
theorem vcV_val : vcV.val = vcN := bwv_val (by unfold vcN; norm_num)
theorem cnV_val : cnV.val = cnN := bwv_val (by unfold cnN; norm_num)
theorem kbV_val : kbV.val = kbN := bwv_val (by unfold kbN; norm_num)

theorem wav {x o : U64} (h : x.val + o.val < 2 ^ 64) : (wa x o).val = x.val + o.val := wadd_val h

/-! ## The spec state -/

def vcpuV : Fl4SpecA64.Vcpu :=
  { (default : Fl4SpecA64.Vcpu) with
    vcpuTcb := none
    vcpuVppiMasked := fun _ => false
    vcpuExt := { ExtVcpu.blank with runCaller := some (specPtr tV) } }

def tcbV : Fl4SpecA64.Tcb :=
  { rootTcbA with
    tcbState := .ext .runningVM
    tcbArch := { rootTcbA.tcbArch with tcbVcpu := none }
    tcbExt := { rootTcbA.tcbExt with tcbRunVcpu := some (specPtr vcV) } }

def khV : Fl4SpecA64.KHeap := fun p =>
  if p = specPtr tV then some (.tcb tcbV)
  else if p = specPtr vcV then some (.archObj (.vcpu vcpuV))
  else none

def σ0 : Fl4SpecA64.State Unit := witSA wNow 0#u64 ⟨Fl4SpecA64.MIN_BUDGET⟩ (fun _ => 0#u64)

def σV : Fl4SpecA64.State Unit :=
  { σ0 with
    kheap := khV
    curThread := specPtr tV
    schedulerAction := .resumeCurThread
    archState := { σ0.archState with armCurrentVcpu := none } }

/-! ## The store -/

def capW : BitVec 64 × BitVec 64 := Fl4ProofsA64.P1.CapRt.encodeF (.Vcpu vcV)

def mW (n : Nat) : U64 :=
  if vcN + 64 ≤ n ∧ n < vcN + 64 + 512 ∧ n % 8 = 0 then ⟨fl4VcpuRegGet vcpuV ((n - vcN - 64) / 8)⟩
  else if n = tN + 3328 then 8#u64
  else if n = tN + 3672 then vcV
  else if n = vcN + 24 then tV
  else if n = cnN then ⟨capW.1⟩
  else if n = cnN + 8 then ⟨capW.2⟩
  else 0#u64

def mV (b : U64) : U64 := mW b.val

def sV : BS := BS.of mV kbV 0#u64

/-! ## The ghosts -/

def thV : TypedHeapA := fun p =>
  if p = tV then some .tcb else if p = cnV then some (.cnode 1) else if p = vcV then some (.other 4096) else none

def ZV : XSetsA :=
  { witZA with th := thV, T := {tV}, C := ∅, Cs := ∅, V := {vcV}, Pp := ∅, S1 := ∅, Y := ∅ }

def OSV : Set U64 := {cnV}

/-! ## Address and word facts -/

def ZeroN (n : Nat) : Prop :=
  (n < vcN + 64 ∨ vcN + 64 + 512 ≤ n ∨ n % 8 ≠ 0) ∧ n ≠ tN + 3328 ∧ n ≠ tN + 3672 ∧ n ≠ vcN + 24 ∧ n ≠ cnN ∧
    n ≠ cnN + 8

macro "omg" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [tN, vcN, cnN, kbN, ksSizeA, ZeroN] at *; omega))

theorem waK (x : U64) (n : Nat) (o : U64) (k : Nat) (hx : x.val = n) (ho : o.val = k) (h : n + k < 2 ^ 64) :
    (wa x o).val = n + k := by
  rw [wav (by rw [hx, ho]; exact h), hx, ho]

theorem tV_ne0 : tV ≠ 0#u64 := fun h => by
  have := congrArg UScalar.val h; rw [tV_val] at this; simp [tN] at this
theorem vcV_ne0 : vcV ≠ 0#u64 := fun h => by
  have := congrArg UScalar.val h; rw [vcV_val] at this; simp [vcN] at this
theorem tV_ne_vcV : tV ≠ vcV := fun h => by
  have := congrArg UScalar.val h; rw [tV_val, vcV_val] at this; simp [tN, vcN] at this
theorem sp_tV_ne_vcV : specPtr tV ≠ specPtr vcV := fun h => tV_ne_vcV (specPtr_inj h)

theorem optRef_tV : optRefA tV = some (specPtr tV) := by unfold optRefA; rw [if_neg tV_ne0]
theorem optRef_vcV : optRefA vcV = some (specPtr vcV) := by unfold optRefA; rw [if_neg vcV_ne0]
theorem optRef_zero : optRefA 0#u64 = none := by unfold optRefA; rw [if_pos rfl]

theorem mV_wa (x : U64) (xn : Nat) (hx : x.val = xn) (o : U64) (k : Nat) (ho : o.val = k)
    (h : xn + k < 2 ^ 64) : mV (wa x o) = mW (xn + k) := by
  unfold mV; rw [wav (by rw [hx, ho]; exact h), hx, ho]

macro "mw_tac" : tactic => `(tactic| (unfold mW; simp (config := { decide := true }) [tN, vcN, cnN]))

theorem mW_st : mW (tN + 3328) = 8#u64 := by mw_tac
theorem mW_run : mW (tN + 3672) = vcV := by mw_tac
theorem mW_bind : mW (tN + 3664) = 0#u64 := by mw_tac
theorem mW_vc0 : mW vcN = 0#u64 := by mw_tac
theorem mW_vc8 : mW (vcN + 8) = 0#u64 := by mw_tac
theorem mW_vc16 : mW (vcN + 16) = 0#u64 := by mw_tac
theorem mW_vc24 : mW (vcN + 24) = tV := by mw_tac
theorem mW_vc32 : mW (vcN + 32) = 0#u64 := by mw_tac
theorem mW_vc40 : mW (vcN + 40) = 0#u64 := by mw_tac
theorem mW_cn0 : mW cnN = ⟨capW.1⟩ := by mw_tac
theorem mW_cn8 : mW (cnN + 8) = ⟨capW.2⟩ := by mw_tac
theorem mW_reg (i : Nat) (hi : i < 64) : mW (vcN + 64 + 8 * i) = ⟨fl4VcpuRegGet vcpuV i⟩ := by
  unfold mW
  have h1 : vcN + 64 ≤ vcN + 64 + 8 * i ∧ vcN + 64 + 8 * i < vcN + 64 + 512 ∧ (vcN + 64 + 8 * i) % 8 = 0 := by
    unfold vcN; omega
  rw [if_pos h1]
  have : (vcN + 64 + 8 * i - vcN - 64) / 8 = i := by omega
  rw [this]

/-- A word off every special address is `0`. -/
theorem mW_zero (n : Nat) (h1 : n < vcN + 64 ∨ vcN + 64 + 512 ≤ n ∨ n % 8 ≠ 0) (h2 : n ≠ tN + 3328)
    (h3 : n ≠ tN + 3672) (h4 : n ≠ vcN + 24) (h5 : n ≠ cnN) (h6 : n ≠ cnN + 8) : mW n = 0#u64 := by
  unfold mW
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem mW_zero' {n : Nat} (h : ZeroN n) : mW n = 0#u64 :=
  mW_zero n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem mW_un {n : Nat} (h : n % 8 ≠ 0) : mW n = 0#u64 := by
  unfold mW
  split_ifs <;> first | omg | rfl

theorem bmem (b : U64) : bL.mem sV b = mV b := by
  by_cases ha : Aligned b
  · exact BS.of_m _ _ _ ha
  · have hn : ¬ b.val % 8 = 0 := ha
    exact (BS.m_un _ ha).trans (mW_un hn).symm

/-! ## The spec heap -/

theorem khV_t : σV.kheap (specPtr tV) = some (.tcb tcbV) := by
  change khV (specPtr tV) = _; unfold khV; rw [if_pos rfl]
theorem khV_vc : σV.kheap (specPtr vcV) = some (.archObj (.vcpu vcpuV)) := by
  change khV (specPtr vcV) = _; unfold khV; rw [if_neg sp_tV_ne_vcV.symm, if_pos rfl]
theorem khV_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σV.kheap p = some ko) :
    (p = specPtr tV ∧ ko = .tcb tcbV) ∨ (p = specPtr vcV ∧ ko = .archObj (.vcpu vcpuV)) := by
  change khV p = some ko at h
  unfold khV at h
  by_cases e1 : p = specPtr tV
  · rw [if_pos e1] at h; exact Or.inl ⟨e1, (Option.some.inj h).symm⟩
  · rw [if_neg e1] at h
    by_cases e2 : p = specPtr vcV
    · rw [if_pos e2] at h; exact Or.inr ⟨e2, (Option.some.inj h).symm⟩
    · rw [if_neg e2] at h; cases h

/-! ## `VcPlacedA`, `VcpuCoreA` -/

/-- The slots of `thV`: the two `cn` slots and the seven `t` slots. -/
theorem slot_vals {y : U64} (hy : IsSlotA thV y) :
    (∃ i, i < 2 ∧ y.val = cnN + 32 * i) ∨ (∃ i, i < 7 ∧ y.val = tN + 32 * i) := by
  obtain ⟨p0, ⟨r, hr, i, hi, e⟩ | ⟨hr, i, hi, e⟩⟩ := hy
  · have h1 : p0 = cnV ∧ r = 1 := by
      unfold thV at hr
      by_cases a1 : p0 = tV
      · rw [if_pos a1] at hr; cases hr
      · rw [if_neg a1] at hr
        by_cases a2 : p0 = cnV
        · rw [if_pos a2] at hr; exact ⟨a2, by cases hr; rfl⟩
        · rw [if_neg a2] at hr
          by_cases a3 : p0 = vcV
          · rw [if_pos a3] at hr; cases hr
          · rw [if_neg a3] at hr; cases hr
    obtain ⟨rfl, rfl⟩ := h1
    refine Or.inl ⟨i, by simpa using hi, ?_⟩
    rw [e, slotAddrA_sp]
    show (cnV.bv + BitVec.ofNat 64 i * 32#64).toNat = _
    have h2 : i < 2 := by simpa using hi
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := cnV_val
    change cnV.bv.toNat = cnN at this
    rw [this]
    have : (32#64 : BitVec 64).toNat = 32 := rfl
    rw [this]
    unfold cnN
    omega
  · have h1 : p0 = tV := by
      unfold thV at hr
      by_cases a1 : p0 = tV
      · exact a1
      · rw [if_neg a1] at hr
        by_cases a2 : p0 = cnV
        · rw [if_pos a2] at hr; cases hr
        · rw [if_neg a2] at hr
          by_cases a3 : p0 = vcV
          · rw [if_pos a3] at hr; cases hr
          · rw [if_neg a3] at hr; cases hr
    subst h1
    refine Or.inr ⟨i, by unfold tcbSlotsA at hi; exact hi, ?_⟩
    rw [e, slotAddrA_sp]
    show (tV.bv + BitVec.ofNat 64 i * 32#64).toNat = _
    have h2 : i < 7 := by unfold tcbSlotsA at hi; exact hi
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := tV_val
    change tV.bv.toNat = tN at this
    rw [this]
    have : (32#64 : BitVec 64).toNat = 32 := rfl
    rw [this]
    unfold tN
    omega

theorem decodeF_null : Fl4ProofsA64.P1.CapRt.decodeF 0#64 0#64 = .Null :=
  Fl4ProofsA64.P1.CapRt.rt_Null (by unfold Fl4ProofsA64.P1.CapRt.EncWf; trivial)

theorem canon_vcV : Fl4ProofsA64.P1.CapRt.Canonical vcV := by
  right
  intro j hj h47
  unfold vcV bwv vcN
  revert j
  decide

theorem capAt_vcpu : capAtA (bL.mem sV) cnV = .Vcpu vcV := by
  unfold capAtA
  have e0 : (bL.mem sV cnV).bv = capW.1 := by rw [bmem, mV, cnV_val, mW_cn0]
  have e1 : (bL.mem sV (wa cnV 8#u64)).bv = capW.2 := by
    rw [bmem, mV_wa cnV cnN cnV_val 8#u64 8 rfl (by unfold cnN; norm_num), mW_cn8]
  rw [e0, e1]
  exact Fl4ProofsA64.P1.CapRt.rt_Vcpu vcV canon_vcV

theorem capAt_zero {y : U64} (h0 : bL.mem sV y = 0#u64) (h8 : bL.mem sV (wa y 8#u64) = 0#u64) :
    capAtA (bL.mem sV) y = .Null := by
  unfold capAtA
  rw [h0, h8]
  exact decodeF_null


theorem slot_zero {y : U64} (hy : IsSlotA thV y) (hc : y.val ≠ cnN) :
    bL.mem sV y = 0#u64 ∧ bL.mem sV (wa y 8#u64) = 0#u64 := by
  rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · refine ⟨?_, ?_⟩
    · rw [bmem, mV, hv]; exact mW_zero' (by omg)
    · rw [bmem, mV_wa y (cnN + 32 * i) hv 8#u64 8 rfl (by omg)]; exact mW_zero' (by omg)
  · refine ⟨?_, ?_⟩
    · rw [bmem, mV, hv]; exact mW_zero' (by omg)
    · rw [bmem, mV_wa y (tN + 32 * i) hv 8#u64 8 rfl (by omg)]; exact mW_zero' (by omg)

theorem vmR_core : VcpuCoreA (L := bL) ZV sV σV where
  obj := by
    intro v hv
    have hv : v = vcV := hv
    subst hv
    refine ⟨vcpuV, khV_vc, ?_, ?_⟩
    · show none = optRefA (mV vcV)
      have : mV vcV = 0#u64 := mW_vc0
      rw [this, optRef_zero]
    · show some (specPtr tV) = optRefA (mV (wa vcV 24#u64))
      rw [mV_wa vcV vcN vcV_val 24#u64 24 rfl (by unfold vcN; norm_num), mW_vc24, optRef_tV]
  back := by
    intro p x h
    rcases khV_cases h with ⟨-, e⟩ | ⟨e, -⟩
    · cases e
    · exact ⟨vcV, rfl, e.symm⟩
  tcb := by
    intro t ht
    have ht : t = tV := ht
    subst ht
    refine ⟨tcbV, khV_t, ?_, ?_⟩
    · show none = optRefA (mV (wa tV 3664#u64))
      rw [mV_wa tV tN tV_val 3664#u64 3664 rfl (by unfold tN; norm_num), mW_bind, optRef_zero]
    · show some (specPtr vcV) = optRefA (mV (runVcpuA tV))
      change _ = optRefA (mV (wa tV 3672#u64))
      rw [mV_wa tV tN tV_val 3672#u64 3672 rfl (by unfold tN; norm_num), mW_run, optRef_vcV]
  cap := by
    intro y hy p hp
    by_cases hc : y.val = cnN
    · have e : y = cnV := UScalar.eq_of_val_eq (by rw [hc, cnV_val])
      subst e
      rw [capAt_vcpu] at hp
      cases hp
      rfl
    · obtain ⟨h0, h8⟩ := slot_zero hy hc
      rw [capAt_zero h0 h8] at hp
      cases hp

theorem vmR_placed : VcPlacedA ZV OSV ∅ (bL.ksb sV) where
  al := by
    intro v hv
    have hv : v = vcV := hv
    subst hv
    refine ⟨vcV_ne0, ?_, ?_⟩ <;> rw [vcV_val] <;> unfold vcN <;> omega
  al_t := by
    intro t ht
    have ht : t = tV := ht
    subst ht
    change tV.val % 8 = 0
    rw [tV_val]; unfold tN; omega
  al_os := by
    intro y hy
    have hy : y = cnV := hy
    subst hy
    change cnV.val % 8 = 0
    rw [cnV_val]; unfold cnN; omega
  al_slot := by
    intro y hy
    change y.val % 8 = 0
    rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ <;> rw [hv]
    · unfold cnN; omega
    · unfold tN; omega
  al_ksb := by
    change kbV.val % 8 = 0
    rw [kbV_val]; unfold kbN; omega
  disj_os := by
    rintro b ⟨v, hv, o, ho, ho8, rfl⟩ y hy
    have hv : v = vcV := hv
    have hy : y = cnV := hy
    subst hv hy
    have hb : (wa vcV o).val = vcN + o.val := waK vcV vcN o o.val vcV_val rfl (by omg)
    have h8 : (wa cnV 8#u64).val = cnN + 8 := waK cnV cnN 8#u64 8 cnV_val rfl (by omg)
    have h16 : (wa cnV 16#u64).val = cnN + 16 := waK cnV cnN 16#u64 16 cnV_val rfl (by omg)
    have h24 : (wa cnV 24#u64).val = cnN + 24 := waK cnV cnN 24#u64 24 cnV_val rfl (by omg)
    have hc := cnV_val
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := congrArg UScalar.val h; rw [hb] at this; omg
    · have := congrArg UScalar.val h; rw [hb, h8] at this; omg
    · have := congrArg UScalar.val h; rw [hb, h16] at this; omg
    · have := congrArg UScalar.val h; rw [hb, h24] at this; omg
  disj_slots := by
    rintro b ⟨v, hv, o, ho, ho8, rfl⟩ y hy
    have hv : v = vcV := hv
    subst hv
    have hb : (wa vcV o).val = vcN + o.val := waK vcV vcN o o.val vcV_val rfl (by omg)
    have y8 : (wa y 8#u64).val = y.val + 8 := by
      rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ <;> exact waK y y.val 8#u64 8 rfl rfl (by omg)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg UScalar.val h; rw [hb] at this
      rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ <;> omg
    · have := congrArg UScalar.val h; rw [hb, y8] at this
      rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ <;> omg
  disj_tcb := by
    intro v hv t ht ov ot hov hot
    have hv : v = vcV := hv
    have ht : t = tV := ht
    subst hv ht
    intro h
    have := congrArg UScalar.val h
    rw [wav (by rw [vcV_val]; unfold vcN; omega), wav (by rw [tV_val]; unfold tN; omega), vcV_val, tV_val] at this
    unfold vcN tN at this; omega
  disj_sc := by
    intro v hv c hc; exact absurd hc (Set.notMem_empty _)
  disj_ks := by
    rintro b ⟨v, hv, o, ho, ho8, rfl⟩
    have hv : v = vcV := hv
    subst hv
    rw [wav (by rw [vcV_val]; unfold vcN; omega), vcV_val]
    change ¬ ((kbV.val ≤ _) ∧ _)
    rw [kbV_val]; unfold vcN kbN ksSizeA; omega
  disj_vs := by
    rintro b ⟨v, hv, o, ho, ho8, hbo⟩ h
    have hv : v = vcV := hv
    subst hv
    have hb : (wa vcV o).val = vcN + o.val := waK vcV vcN o o.val vcV_val rfl (by omg)
    cases h with
    | asid hi hh =>
      have e := atAF_valA (kb := bL.ksb sV) (hi := hi) (by change kbV.val + 788736 ≤ _; rw [kbV_val]; omg) hh
      have e2 := congrArg UScalar.val hbo
      rw [hb] at e2
      have hk : (bL.ksb sV).val = kbN := kbV_val
      omg
    | pool p lo hp hl => exact absurd hp (Set.notMem_empty _)
    | pt p i hp hi => exact absurd hp (Set.notMem_empty _)
    | high y i hy hi => exact absurd hy (Set.notMem_empty _)
  disj_ub := by
    intro b _ hb; exact absurd hb (Set.notMem_empty _)

theorem vmR_sact : SActVmA σV where
  f1 := by intro u h; exact absurd h (by intro e; cases e)
  f2 := ⟨tcbV, khV_t, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem mV_vc0 : bL.mem sV vcV = 0#u64 := by rw [bmem, mV, vcV_val]; exact mW_vc0
theorem mV_bind : bL.mem sV (wa tV 3664#u64) = 0#u64 := by
  rw [bmem, mV_wa tV tN tV_val 3664#u64 3664 rfl (by unfold tN; norm_num)]; exact mW_bind
theorem mV_run : bL.mem sV (runVcpuA tV) = vcV := by
  change mV (wa tV 3672#u64) = _
  rw [mV_wa tV tN tV_val 3672#u64 3672 rfl (by unfold tN; norm_num)]; exact mW_run
theorem mV_vc24 : bL.mem sV (wa vcV 24#u64) = tV := by
  rw [bmem, mV_wa vcV vcN vcV_val 24#u64 24 rfl (by unfold vcN; norm_num)]; exact mW_vc24
theorem mV_st : bL.mem sV (stA tV) = sched.TS_RUNNING_VM := by
  rw [stA_eq, bmem, mV_wa tV tN tV_val 3328#u64 3328 rfl (by unfold tN; norm_num), mW_st]
  apply UScalar.eq_of_val_eq
  rw [Fl4ProofsA64.P0.Consts.sched.TS_RUNNING_VM.val_eq]; rfl

theorem vcpuV_of {v : U64} {x : Fl4SpecA64.Vcpu} (h : σV.kheap (specPtr v) = some (.archObj (.vcpu x))) :
    v = vcV ∧ x = vcpuV := by
  rcases khV_cases h with ⟨-, e⟩ | ⟨e, e2⟩
  · cases e
  · exact ⟨specPtr_inj e, by cases e2; rfl⟩

theorem vmR_rel : VcpuRelA (L := bL) ZV OSV ∅ sV σV where
  core := vmR_core
  owner := by
    intro v hv
    have hv : v = vcV := hv
    subst hv
    change (bL.mem sV (wa vcV 8#u64)).val ≤ 128
    rw [bmem]
    rw [mV_wa vcV vcN vcV_val 8#u64 8 rfl (by unfold vcN; norm_num), mW_vc8]
    simp
  vppi := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuV_of h
    change mV (wa vcV 16#u64) = _
    rw [mV_wa vcV vcN vcV_val 16#u64 16 rfl (by unfold vcN; norm_num), mW_vc16]
    simp [vcpuV]
  runOff := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuV_of h
    change (bL.mem sV (wa vcV 32#u64)).bv = _
    rw [bmem]
    rw [mV_wa vcV vcN vcV_val 32#u64 32 rfl (by unfold vcN; norm_num), mW_vc32]
    simp [vcpuV, ExtVcpu.blank]
  runOut := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuV_of h
    change (bL.mem sV (wa vcV 40#u64)).bv = _ ∧ _
    rw [bmem]
    rw [mV_wa vcV vcN vcV_val 40#u64 40 rfl (by unfold vcN; norm_num), mW_vc40]
    simp [vcpuV, ExtVcpu.blank]
  regs := by
    intro v hv x h i hi
    obtain ⟨rfl, rfl⟩ := vcpuV_of h
    have ho : (vcpuRegOffA i).val = 64 + 8 * i := by
      show (BitVec.ofNat 64 (64 + 8 * i)).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold vcpuRegWA
    change (bL.mem sV (wa vcV (vcpuRegOffA i))).bv = _
    rw [bmem]
    rw [mV_wa vcV vcN vcV_val _ (64 + 8 * i) ho (by unfold vcN; omega), ← Nat.add_assoc, mW_reg i hi]
  bind_v2t := by
    intro v hv t ht tne
    have hv : v = vcV := hv
    subst hv
    exact absurd (ht.symm.trans mV_vc0) tne
  bind_t2v := by
    intro t ht v hv vne
    have ht : t = tV := ht
    subst ht
    exact absurd (hv.symm.trans mV_bind) vne
  run_v2c := by
    intro v hv c hc cne
    have hv : v = vcV := hv
    subst hv
    have : c = tV := hc.symm.trans mV_vc24
    subst this
    exact ⟨rfl, mV_run⟩
  run_c2v := by
    intro c hc v hv vne
    have hc : c = tV := hc
    subst hc
    have : v = vcV := hv.symm.trans mV_run
    subst this
    exact ⟨rfl, mV_vc24⟩
  run_state := by
    intro c hc _
    have hc : c = tV := hc
    subst hc
    exact mV_st
  bind_run_disj := by
    intro t ht h
    have ht : t = tV := ht
    subst ht
    exact absurd mV_bind h
  idle_no_vcpu := by
    intro c hc; exact absurd hc (Set.notMem_empty _)
  live := by
    intro v hv _
    have hv : v = vcV := hv
    subst hv
    exact ⟨cnV, rfl, capAt_vcpu⟩
  arch := rfl
  place := vmR_placed

end

end Fl4ProofsA64.P3.Wit.Vm
