/-
P1 (aarch64, A64-S1A gen 2): **`VcH`, the ghost VCPU set's heap objects, as a state invariant beside `VcCap`**
(Architect ruling 03:05Z, item 1, option 1; gen 1's stop-first finding `S1aNonUser.vcH_not_of_words`: `VcH` does not
follow from `VcTy` / `VcOK` / `VcCap` / `HeapOK` at one state).

* **`VcH H Vc`**: every VCPU of the ghost set `Vc` is the base of a 4 KiB `other 12` heap object (AArch64
  `bits::VCPU` = 12, QueueRetype's `newKind 12 _ = some (.other 12)`). Its own predicate, carried flat as MdbScP's
  `VcCap` is (no field of an a64 record).
* **Arms keeping `H` and `Vc`** (deletion / revoke / CNode ops / IPC / scheduling / IRQ / register / VCPU-read, Assign:
  every P1 arm but retype and MakePool runs over the decode's `H` and `Vc`): `VcH` is unchanged (nothing to prove;
  `VcCap`'s counterparts there are MdbVcCap's `syscall.decode_invocation.cnode_vcc` and `VcCap.of_domQ` /
  `cdt.revoke.vcCap`). MakePool grows `H` (`PoolH`, MdbPoolG) with `Vc` kept: **`VcH.grow`**.
* **Retype** (mirrors MdbVcCap's **`UtEnd.vc`**): **`UtEnd.vcH`** — at a creation's end `VcH` holds over the kept
  VCPUs and the new ones, `VcKeptR H Vc lo hi ∪ NewVc nt aligned us win` (MdbVcCap's `NewVc`): a kept VCPU's object
  is in the kept heap or inside the hole (`UtX.kept`), and is not inside the hole unless it meets the region; a new
  base of a type-12 retype holds `newKind 12 us = some (.other 12)` (a RAM retype: **`UtArgs.dev12`**, untyped.rs:66
  rejects non-frame types on a device untyped).
* **Reset** (the ruling's reset form `Vc \ RegionD`, owed for `VcCap`, MdbVcCap docstring / handoff §107):
  **`VcKeptR H Vc lo hi`** (`Vc` without the VCPUs meeting the region) and **`VcH.drop`** over
  `H.drop (RegionD H lo hi)` (MdbScP's `ScCapP.reset` is the cap-side analogue).
* Boot with no VCPU: **`VcH.empty`**.

Gap for the decode-level top (stated here as hypotheses, not as a premise record): `UtEnd` exports the grown heap's
objects backward only (`UtEnd.ex`) and forward only for CNodes (`UtEnd.newo`); the new objects' presence `hHn`
(`live0I`'s hypothesis, `dev = false → ∀ j < win, newKind … = some k → H' (bjA …) = some k`) is not exported, and
`hd12` needs `sysLY`'s `UtArgs` (a64 gen 134). `UtEnd.vcH` takes both in exactly those shapes.

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.MdbVcCap
import Fl4ProofsA64.P1.S1aNonUser
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs OS : Set U64}

namespace W7
namespace R
namespace ST

/-- **Every VCPU of `Vc` is a 4 KiB `other 12` heap object** (module docstring). -/
def VcH (H : Heap) (Vc : Set U64) : Prop := ∀ v ∈ Vc, H v = some (.other 12)

/-- The VCPUs of `Vc` not meeting the region `[lo, hi)` (the reset form `Vc \ RegionD`). -/
def VcKeptR (H : Heap) (Vc : Set U64) (lo hi : Nat) : Set U64 := {v | v ∈ Vc ∧ ¬ RegionD H lo hi v}

theorem VcH.empty (H : Heap) : VcH H ∅ := fun _ h => h.elim

theorem VcH.mono {Vc Vc' : Set U64} (h : VcH H Vc) (hs : Vc' ⊆ Vc) : VcH H Vc' := fun v hv => h v (hs hv)

/-- `VcH` along a heap that grows (MakePool's `PoolH`; `VcCapP.mono`'s heap-side counterpart). -/
theorem VcH.grow {H' : Heap} {Vc : Set U64} (h : VcH H Vc) (hg : ∀ q k, H q = some k → H' q = some k) :
    VcH H' Vc := fun v hv => hg _ _ (h v hv)

/-- **The reset form**: over the dropped heap, the VCPUs off the region. -/
theorem VcH.drop {Vc : Set U64} (h : VcH H Vc) (lo hi : Nat) :
    VcH (H.drop (RegionD H lo hi)) (VcKeptR H Vc lo hi) :=
  fun v hv => (Heap.drop_of_not hv.2).trans (h v hv.1)

/-- **A VCPU retype is a RAM retype** (untyped.rs:66; `UtArgs.devK`). -/
theorem UtArgs.dev12 {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev reset : Bool}
    {aligned nt us dest off win : U64} (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h12 : nt.val = 12) : dev = false := by
  cases dev
  · rfl
  · exfalso
    rcases UtArgs.devK hU with h | h | h | h <;> omega

/-- (A64-S1A gen 3) **The kept VCPUs at a creation's end** (`UtEnd.vcH`'s first case, moved). -/
theorem UtEnd.vcKept {Vc : Set U64} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64}
    {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (h : VcH H Vc) : VcH H' (VcKeptR H Vc lo hi) := by
  rintro v ⟨hv, hD⟩
  rcases X.kept v _ (h v hv) with h1 | ⟨i1, i2⟩
  · exact U.grow _ _ h1
  · exfalso
    apply hD
    have hb : (HKind.other 12).bits = 12 := rfl
    rw [hb] at i2
    unfold RegionD MeetsR
    rw [h v hv]
    show ¬ (v.val + 2 ^ 12 ≤ lo ∨ hi ≤ v.val)
    have e2 : (2 : Nat) ^ 12 = 4096 := by norm_num
    rw [e2] at i2 ⊢
    omega

/-- **`VcH` at a creation's end** over the kept and the new VCPUs (module docstring; mirrors `UtEnd.vc`). -/
theorem UtEnd.vcH {Vc : Set U64} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S} {slot p sb : U64}
    {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hd12 : nt.val = 12 → dev = false)
    (hHn : dev = false →
      ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k → H' (bjA aligned (zA nt.val us) j) = some k)
    (h : VcH H Vc) : VcH H' (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) := by
  rintro v (hk | ⟨h12, j, hj, rfl⟩)
  · exact UtEnd.vcKept U X h v hk
  · exact hHn (hd12 h12) j hj _ (by rw [h12]; simp [newKind])

end ST
end R
end W7

end

end Fl4ProofsA64.P1
