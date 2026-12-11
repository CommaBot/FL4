/-
P3 (aarch64, A64 P6 guest-A E4, A1w, part 4): **a concrete `running` + bound-VCPU world, at the VCPU slices.**

The world B (the start state of the guest-B entries, B1: "the caller of a bound-VCPU entry is not in `TS_RUNNING_VM`"): one thread
`t` (`TS_RUNNING`, `tcbVcpu = vc`, no run link), one VCPU `vc` (`vcpuTcb = t`, no run caller), one CNode slot holding the `Vcpu vc`
cap (`VcpuRelA.live`). As world R (`A64WitVmWorldA`), a slice world: not the `w1` boot world, `ZB.Cs = ZB.C = ∅`.

* `vmB_placed : VcPlacedA`, `vmB_core : VcpuCoreA`, `vmB_rel : VcpuRelA`, `vmB_sact : SActA σB`.

Named premises: none. New module.
-/
import Fl4ProofsA64.P3.A64WitVmWorldA
import Fl4ProofsA64.P3.VcpuRelA
import Fl4ProofsA64.P3.Stage3KEntryFinishA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit.VmB
open Fl4ProofsA64.P3.Wit.Vm
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Vcpu Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section
open Classical

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec state -/

def vcpuB : Fl4SpecA64.Vcpu :=
  { (default : Fl4SpecA64.Vcpu) with
    vcpuTcb := some (specPtr tV)
    vcpuVppiMasked := fun _ => false
    vcpuExt := ExtVcpu.blank }

def tcbB : Fl4SpecA64.Tcb :=
  { rootTcbA with
    tcbState := .running
    tcbArch := { rootTcbA.tcbArch with tcbVcpu := some (specPtr vcV) }
    tcbExt := { rootTcbA.tcbExt with tcbRunVcpu := none } }

def khB : Fl4SpecA64.KHeap := fun p =>
  if p = specPtr tV then some (.tcb tcbB)
  else if p = specPtr vcV then some (.archObj (.vcpu vcpuB))
  else none


def σB : Fl4SpecA64.State Unit :=
  { σ0 with
    kheap := khB
    curThread := specPtr tV
    schedulerAction := .resumeCurThread
    archState := { σ0.archState with armCurrentVcpu := none } }

/-! ## The store -/


def mWB (n : Nat) : U64 :=
  if vcN + 64 ≤ n ∧ n < vcN + 64 + 512 ∧ n % 8 = 0 then ⟨fl4VcpuRegGet vcpuB ((n - vcN - 64) / 8)⟩
  else if n = tN + 3328 then 1#u64
  else if n = tN + 3664 then vcV
  else if n = vcN then tV
  else if n = cnN then ⟨capW.1⟩
  else if n = cnN + 8 then ⟨capW.2⟩
  else 0#u64

def mVB (b : U64) : U64 := mWB b.val

def sB : BS := BS.of mVB kbV 0#u64

/-! ## Address and word facts -/






def ZeroNB (n : Nat) : Prop :=
  (n < vcN + 64 ∨ vcN + 64 + 512 ≤ n ∨ n % 8 ≠ 0) ∧ n ≠ tN + 3328 ∧ n ≠ tN + 3664 ∧ n ≠ vcN ∧ n ≠ cnN ∧
    n ≠ cnN + 8

macro "omgB" : tactic =>
  `(tactic| (simp (config := { failIfUnchanged := false }) only [tN, vcN, cnN, kbN, ksSizeA, ZeroNB] at *; omega))

theorem mVB_wa (x : U64) (xn : Nat) (hx : x.val = xn) (o : U64) (k : Nat) (ho : o.val = k)
    (h : xn + k < 2 ^ 64) : mVB (wa x o) = mWB (xn + k) := by
  unfold mVB; rw [wav (by rw [hx, ho]; exact h), hx, ho]

macro "mwB_tac" : tactic => `(tactic| (unfold mWB; simp (config := { decide := true }) [tN, vcN, cnN]))

theorem mWB_run : mWB (tN + 3672) = 0#u64 := by mwB_tac
theorem mWB_bind : mWB (tN + 3664) = vcV := by mwB_tac
theorem mWB_vc0 : mWB vcN = tV := by mwB_tac
theorem mWB_vc8 : mWB (vcN + 8) = 0#u64 := by mwB_tac
theorem mWB_vc16 : mWB (vcN + 16) = 0#u64 := by mwB_tac
theorem mWB_vc24 : mWB (vcN + 24) = 0#u64 := by mwB_tac
theorem mWB_vc32 : mWB (vcN + 32) = 0#u64 := by mwB_tac
theorem mWB_vc40 : mWB (vcN + 40) = 0#u64 := by mwB_tac
theorem mWB_cn0 : mWB cnN = ⟨capW.1⟩ := by mwB_tac
theorem mWB_cn8 : mWB (cnN + 8) = ⟨capW.2⟩ := by mwB_tac
theorem mWB_reg (i : Nat) (hi : i < 64) : mWB (vcN + 64 + 8 * i) = ⟨fl4VcpuRegGet vcpuB i⟩ := by
  unfold mWB
  have h1 : vcN + 64 ≤ vcN + 64 + 8 * i ∧ vcN + 64 + 8 * i < vcN + 64 + 512 ∧ (vcN + 64 + 8 * i) % 8 = 0 := by
    unfold vcN; omega
  rw [if_pos h1]
  have : (vcN + 64 + 8 * i - vcN - 64) / 8 = i := by omega
  rw [this]

/-- A word off every special address is `0`. -/
theorem mWB_zero (n : Nat) (h1 : n < vcN + 64 ∨ vcN + 64 + 512 ≤ n ∨ n % 8 ≠ 0) (h2 : n ≠ tN + 3328)
    (h3 : n ≠ tN + 3664) (h4 : n ≠ vcN) (h5 : n ≠ cnN) (h6 : n ≠ cnN + 8) : mWB n = 0#u64 := by
  unfold mWB
  rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem mWB_zeroB' {n : Nat} (h : ZeroNB n) : mWB n = 0#u64 :=
  mWB_zero n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem mWB_un {n : Nat} (h : n % 8 ≠ 0) : mWB n = 0#u64 := by
  unfold mWB
  split_ifs <;> first | omgB | rfl

theorem bmemB (b : U64) : bL.mem sB b = mVB b := by
  by_cases ha : Aligned b
  · exact BS.of_m _ _ _ ha
  · have hn : ¬ b.val % 8 = 0 := ha
    exact (BS.m_un _ ha).trans (mWB_un hn).symm

/-! ## The spec heap -/

theorem khB_t : σB.kheap (specPtr tV) = some (.tcb tcbB) := by
  change khB (specPtr tV) = _; unfold khB; rw [if_pos rfl]
theorem khB_vc : σB.kheap (specPtr vcV) = some (.archObj (.vcpu vcpuB)) := by
  change khB (specPtr vcV) = _; unfold khB; rw [if_neg sp_tV_ne_vcV.symm, if_pos rfl]
theorem khB_cases {p : Fl4SpecA64.ObjRef} {ko : Fl4SpecA64.KernelObject} (h : σB.kheap p = some ko) :
    (p = specPtr tV ∧ ko = .tcb tcbB) ∨ (p = specPtr vcV ∧ ko = .archObj (.vcpu vcpuB)) := by
  change khB p = some ko at h
  unfold khB at h
  by_cases e1 : p = specPtr tV
  · rw [if_pos e1] at h; exact Or.inl ⟨e1, (Option.some.inj h).symm⟩
  · rw [if_neg e1] at h
    by_cases e2 : p = specPtr vcV
    · rw [if_pos e2] at h; exact Or.inr ⟨e2, (Option.some.inj h).symm⟩
    · rw [if_neg e2] at h; cases h

/-! ## `VcPlacedA`, `VcpuCoreA` -/

/-- The slots of `thV`: the two `cn` slots and the seven `t` slots. -/



theorem capAt_vcpuB : capAtA (bL.mem sB) cnV = .Vcpu vcV := by
  unfold capAtA
  have e0 : (bL.mem sB cnV).bv = capW.1 := by rw [bmemB, mVB, cnV_val, mWB_cn0]
  have e1 : (bL.mem sB (wa cnV 8#u64)).bv = capW.2 := by
    rw [bmemB, mVB_wa cnV cnN cnV_val 8#u64 8 rfl (by unfold cnN; norm_num), mWB_cn8]
  rw [e0, e1]
  exact Fl4ProofsA64.P1.CapRt.rt_Vcpu vcV canon_vcV

theorem capAt_zeroB {y : U64} (h0 : bL.mem sB y = 0#u64) (h8 : bL.mem sB (wa y 8#u64) = 0#u64) :
    capAtA (bL.mem sB) y = .Null := by
  unfold capAtA
  rw [h0, h8]
  exact decodeF_null


theorem slot_zeroB {y : U64} (hy : IsSlotA thV y) (hc : y.val ≠ cnN) :
    bL.mem sB y = 0#u64 ∧ bL.mem sB (wa y 8#u64) = 0#u64 := by
  rcases slot_vals hy with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · refine ⟨?_, ?_⟩
    · rw [bmemB, mVB, hv]; exact mWB_zeroB' (by omgB)
    · rw [bmemB, mVB_wa y (cnN + 32 * i) hv 8#u64 8 rfl (by omgB)]; exact mWB_zeroB' (by omgB)
  · refine ⟨?_, ?_⟩
    · rw [bmemB, mVB, hv]; exact mWB_zeroB' (by omgB)
    · rw [bmemB, mVB_wa y (tN + 32 * i) hv 8#u64 8 rfl (by omgB)]; exact mWB_zeroB' (by omgB)

theorem vmB_placed : VcPlacedA ZV OSV ∅ (bL.ksb sB) := Vm.vmR_placed

theorem vmB_core : VcpuCoreA (L := bL) ZV sB σB where
  obj := by
    intro v hv
    have hv : v = vcV := hv
    subst hv
    refine ⟨vcpuB, khB_vc, ?_, ?_⟩
    · show some (specPtr tV) = optRefA (mVB vcV)
      have : mVB vcV = tV := by rw [mVB, vcV_val]; exact mWB_vc0
      rw [this, optRef_tV]
    · show none = optRefA (mVB (wa vcV 24#u64))
      rw [mVB_wa vcV vcN vcV_val 24#u64 24 rfl (by unfold vcN; norm_num), mWB_vc24, optRef_zero]
  back := by
    intro p x h
    rcases khB_cases h with ⟨-, e⟩ | ⟨e, -⟩
    · cases e
    · exact ⟨vcV, rfl, e.symm⟩
  tcb := by
    intro t ht
    have ht : t = tV := ht
    subst ht
    refine ⟨tcbB, khB_t, ?_, ?_⟩
    · show some (specPtr vcV) = optRefA (mVB (wa tV 3664#u64))
      rw [mVB_wa tV tN tV_val 3664#u64 3664 rfl (by unfold tN; norm_num), mWB_bind, optRef_vcV]
    · show none = optRefA (mVB (runVcpuA tV))
      change _ = optRefA (mVB (wa tV 3672#u64))
      rw [mVB_wa tV tN tV_val 3672#u64 3672 rfl (by unfold tN; norm_num), mWB_run, optRef_zero]
  cap := by
    intro y hy p hp
    by_cases hc : y.val = cnN
    · have e : y = cnV := UScalar.eq_of_val_eq (by rw [hc, cnV_val])
      subst e
      rw [capAt_vcpuB] at hp
      cases hp
      rfl
    · obtain ⟨h0, h8⟩ := slot_zeroB hy hc
      rw [capAt_zeroB h0 h8] at hp
      cases hp


theorem vmB_sact : SActA σB where
  f1 := by intro u h; exact absurd h (by intro e; cases e)
  f2 := ⟨tcbB, khB_t, Or.inl rfl⟩

theorem mVB_vc0 : bL.mem sB vcV = tV := by rw [bmemB, mVB, vcV_val]; exact mWB_vc0
theorem mVB_bind : bL.mem sB (wa tV 3664#u64) = vcV := by
  rw [bmemB, mVB_wa tV tN tV_val 3664#u64 3664 rfl (by unfold tN; norm_num)]; exact mWB_bind
theorem mVB_run : bL.mem sB (runVcpuA tV) = 0#u64 := by
  change mVB (wa tV 3672#u64) = _
  rw [mVB_wa tV tN tV_val 3672#u64 3672 rfl (by unfold tN; norm_num)]; exact mWB_run
theorem mVB_vc24 : bL.mem sB (wa vcV 24#u64) = 0#u64 := by
  rw [bmemB, mVB_wa vcV vcN vcV_val 24#u64 24 rfl (by unfold vcN; norm_num)]; exact mWB_vc24

theorem vcpuB_of {v : U64} {x : Fl4SpecA64.Vcpu} (h : σB.kheap (specPtr v) = some (.archObj (.vcpu x))) :
    v = vcV ∧ x = vcpuB := by
  rcases khB_cases h with ⟨-, e⟩ | ⟨e, e2⟩
  · cases e
  · exact ⟨specPtr_inj e, by cases e2; rfl⟩

theorem vmB_rel : VcpuRelA (L := bL) ZV OSV ∅ sB σB where
  core := vmB_core
  owner := by
    intro v hv
    have hv : v = vcV := hv
    subst hv
    change (bL.mem sB (wa vcV 8#u64)).val ≤ 128
    rw [bmemB]
    rw [mVB_wa vcV vcN vcV_val 8#u64 8 rfl (by unfold vcN; norm_num), mWB_vc8]
    simp
  vppi := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuB_of h
    change mVB (wa vcV 16#u64) = _
    rw [mVB_wa vcV vcN vcV_val 16#u64 16 rfl (by unfold vcN; norm_num), mWB_vc16]
    simp [vcpuB]
  runOff := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuB_of h
    change (bL.mem sB (wa vcV 32#u64)).bv = _
    rw [bmemB]
    rw [mVB_wa vcV vcN vcV_val 32#u64 32 rfl (by unfold vcN; norm_num), mWB_vc32]
    simp [vcpuB, ExtVcpu.blank]
  runOut := by
    intro v hv x h
    obtain ⟨rfl, rfl⟩ := vcpuB_of h
    change (bL.mem sB (wa vcV 40#u64)).bv = _ ∧ _
    rw [bmemB]
    rw [mVB_wa vcV vcN vcV_val 40#u64 40 rfl (by unfold vcN; norm_num), mWB_vc40]
    simp [vcpuB, ExtVcpu.blank]
  regs := by
    intro v hv x h i hi
    obtain ⟨rfl, rfl⟩ := vcpuB_of h
    have ho : (vcpuRegOffA i).val = 64 + 8 * i := by
      show (BitVec.ofNat 64 (64 + 8 * i)).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold vcpuRegWA
    change (bL.mem sB (wa vcV (vcpuRegOffA i))).bv = _
    rw [bmemB]
    rw [mVB_wa vcV vcN vcV_val _ (64 + 8 * i) ho (by unfold vcN; omega), ← Nat.add_assoc, mWB_reg i hi]
  bind_v2t := by
    intro v hv t ht tne
    have hv : v = vcV := hv
    subst hv
    have : t = tV := ht.symm.trans mVB_vc0
    subst this
    exact ⟨rfl, mVB_bind⟩
  bind_t2v := by
    intro t ht v hv vne
    have ht : t = tV := ht
    subst ht
    have : v = vcV := hv.symm.trans mVB_bind
    subst this
    exact ⟨rfl, mVB_vc0⟩
  run_v2c := by
    intro v hv c hc cne
    have hv : v = vcV := hv
    subst hv
    exact absurd (hc.symm.trans mVB_vc24) cne
  run_c2v := by
    intro c hc v hv vne
    have hc : c = tV := hc
    subst hc
    exact absurd (hv.symm.trans mVB_run) vne
  run_state := by
    intro c hc h
    have hc : c = tV := hc
    subst hc
    exact absurd mVB_run h
  bind_run_disj := by
    intro t ht _
    have ht : t = tV := ht
    subst ht
    exact mVB_run
  idle_no_vcpu := by
    intro c hc; exact absurd hc (Set.notMem_empty _)
  live := by
    intro v hv _
    have hv : v = vcV := hv
    subst hv
    exact ⟨cnV, rfl, capAt_vcpuB⟩
  arch := rfl
  place := vmB_placed

end

end Fl4ProofsA64.P3.Wit.VmB
