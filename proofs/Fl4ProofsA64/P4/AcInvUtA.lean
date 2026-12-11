/-
P4 (DESIGN.md §9), S2b, AArch64: **`JStage3EntryA ⇒` every Untyped cap in a spec slot is valid (`UtValid`)**, and its
non-vacuity at `w1` (`w1_acInvUt`). Derives what `AcUtArith.UtValid` assumes (alignment `2^n ∣ p`, `3 ≤ n < 64`,
`f ≤ 2^n`), so the S2b theorem needs no `[J-valid]` premise.

| `UtValid` field | from |
|---|---|
| `aligned` | `UtRV` (`SysInvA.sysl.sys.ur`: `p % 2^sb = 0`), and `sb ≤ 39` (`JStage3A.utBlk`) so adding `pptrShiftA` (a multiple of `2^39`) keeps it |
| `ge3` | `UtRV.ge4` (`4 ≤ sb`) |
| `lt64` | `UtBlk39A` (`sb ≤ 39`) |
| `fi_le` | `UtInvA.fib` (`SysInvA.sysl.sys.stz.1.1`, `MdbST`): `fi ≤ 2^sb` |

The Rust slot is `a` with `IsSlotA th a`, `a ∈ OS` by `J5A` (`FinStA.sub`), and `CapRelA (capAtA mem a) cap`. Premises:
`JStage3EntryA` with `J5 := J5A st` (the concrete J5, as at `w1`). No other premise. New module; no existing statement
changed.
-/
import Fl4ProofsA64.P4.AcInvBridgeA
import Fl4ProofsA64.P4.AcUtArith
import Fl4ProofsA64.P3.Stage3J5A
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

/-- A pointer a multiple of `2^sb` (`sb ≤ 39`) stays one after the pointer shift. -/
theorem specPtr_aligned {p : U64} {sb : Nat} (hsb : sb ≤ 39) (hp : p.val % 2 ^ sb = 0) :
    (specPtr p).toNat % 2 ^ sb = 0 := by
  have hd : 2 ^ sb ∣ 2 ^ 39 := Nat.pow_dvd_pow 2 hsb
  have hS : 2 ^ sb ∣ pptrShiftA.toNat := by
    rw [pptrShiftA_toNat]
    exact Nat.dvd_trans hd (by decide)
  have h64 : 2 ^ sb ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have hpd : 2 ^ sb ∣ p.val := Nat.dvd_of_mod_eq_zero hp
  unfold specPtr
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ h64]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hpd hS)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- The Rust slot a spec slot's cap comes from (the case split of `AcInvA.ofEntry`'s `capOk`). -/
theorem slotCapRel (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {cap : Cap} (hh : HolderOkA σ sl.1) (hc : capsOfState σ sl = some cap) :
    ∃ b, IsSlotA Z.th b ∧ CapRelA (capAtA (L.mem s) b) cap := by
  have SR := X.j.1.st
  rcases hh with ⟨t, hk⟩ | ⟨r, cs, hk, hw⟩
  · have hcm : tcbCnodeMap t sl.2 = some cap := by
      unfold capsOfState at hc; rw [hk] at hc; exact hc
    obtain ⟨i, hi, hidx⟩ := tcbCnodeMap_some hcm
    have hth : Z.th (fl4Ptr sl.1) = some .tcb := X.finCov.tcb sl.1 t hk
    obtain ⟨x, hkx, hsl⟩ := SR.tcb _ hth
    rw [specPtr_fl4Ptr, hk] at hkx
    have hxt : x = t := (KernelObject.tcb.inj (Option.some.inj hkx)).symm
    subst hxt
    obtain ⟨ac, hac, hrel⟩ := hsl i hi
    rw [hidx] at hcm
    have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
    subst hc'
    exact ⟨_, ⟨fl4Ptr sl.1, Or.inr ⟨hth, i, hi, rfl⟩⟩, hrel⟩
  · have hcm : cs sl.2 = some cap := by
      unfold capsOfState at hc; rw [hk] at hc; exact hc
    have hlen : sl.2.length = r := by
      have : sl.2 ∈ dom cs := by simp [dom, hcm]
      rw [hw] at this; exact this
    have hth : Z.th (fl4Ptr sl.1) = some (.cnode r) := X.finCov.cnode sl.1 r cs hk hw
    obtain ⟨cs', hk', -, hsl⟩ := SR.cnode _ r hth
    rw [specPtr_fl4Ptr, hk] at hk'
    have hcs : cs = cs' := (KernelObject.cnode.inj (Option.some.inj hk')).2
    subst hcs
    obtain ⟨ac, hac, hrel⟩ := hsl sl.2 hlen
    have hc' : cap = ac := Option.some.inj (hcm.symm.trans hac)
    subst hc'
    have hs := AbsSlotA.isSlot X.j.1.place (sl := sl)
      ⟨fl4Ptr sl.1, (specPtr_fl4Ptr _).symm, Or.inl (by rw [hlen]; exact hth)⟩
    unfold cslotAddrA at hs
    rw [← specPtr_fl4Ptr sl.1] at hs
    exact ⟨_, hs, hrel⟩

/-- **Every Untyped cap in a spec slot is valid** (module docstring). -/
theorem utValid_of_entry (X : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    {sl : CslotPtr} {dev : Bool} {p : ObjRef} {nn f : Nat} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.untypedCap dev p nn f)) : UtValid p nn f := by
  obtain ⟨b, hb, hw, he⟩ := slotCapRel X hh hc
  have hsub : b ∈ OS := X.j5.2.1 b hb
  have key : ∀ c : capability.Cap, (Cap.untypedCap dev p nn f = absCapA c) →
      ∃ p' sb fi d, c = .Untyped p' sb fi d ∧ p = specPtr p' ∧ nn = sb.val ∧ f = fi.val := by
    intro c h
    cases c <;> simp [absCapA] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hU : ∃ p' sb fi d, capAtA (L.mem s) b = .Untyped p' sb fi d ∧ p = specPtr p' ∧ nn = sb.val ∧ f = fi.val := by
    rcases CapEqA.eq_or_pt he with h | ⟨p', asid', va', h⟩
    · exact key _ h
    · cases h
  obtain ⟨p', sb, fi, d, hcA, rfl, rfl, rfl⟩ := hU
  have hcap : capA st s b = .Untyped p' sb fi d := hcA
  have hR := X.sys.sysl.sys.ur
  have hm := X.sys.sysl.sys.stz.1.1
  obtain ⟨hal, -, hfi⟩ := UtRV.utv hR hm hsub hcap
  have h4 := UtRV.ge4 hR hsub hcap
  have h39 := X.utBlk b hsub p' sb fi d hcap
  refine ⟨by omega, by omega, specPtr_aligned h39 hal, hfi⟩

end

/-! ## Non-vacuity: `w1` -/

open Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit in
/-- **`UtValid` of every Untyped cap at the `w1` boot state on a one-node platform**: `w1_stage3_one` and
`utValid_of_entry`. -/
theorem w1_acInvUt {A : Type} (AR : A → HwRootA → Prop) (ar : machine.Arch A) {a : A}
    (r now mt sl : U64) (uw : U64 → U64) (n : U64) (hAR : AR a bootHwA)
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) :
    ∀ (slot : CslotPtr) (dev : Bool) (p : ObjRef) (nn f : Nat), HolderOkA (w1SUA KB IB 1 now mt sl uw) slot.1 →
      capsOfState (w1SUA KB IB 1 now mt sl uw) slot = some (.untypedCap dev p nn f) → UtValid p nn f :=
  fun _ _ _ _ _ hh hc => utValid_of_entry (w1_stage3_one AR ar r now mt sl uw n hAR h1 hsl hr).toJStage3A hh hc

end

end Fl4ProofsA64.P4
