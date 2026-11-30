/-
P1 (aarch64, A64-S1A gen 4): **the two explicit conjuncts of P2-A64X's `EpochA` at a serial state, and the joint
`VcCap ∧ VcH` over one VCPU set across `untyped::decode`** (Architect ruling 04:17Z, items 1–3).

* **Item 1, the ASID table off the VCPUs.** The table `[kb + 772352, kb + 773376)` is 1 KiB, a VCPU (`VcH`: a 4 KiB
  `other 12` heap object) is off the block, inside the globals `[kb, kb + 223488)` or inside the table
  (`HeapKsOff`'s `other` half): the last cannot hold (4096 > 1024), the first two miss the table.
  * **`HeapKsOff.vcTabB`**: byte form (`¬ (v ≤ b < v + 4096)` for every table byte `b`; P2's `InW v 4096 b`).
  * **`HeapKsOff.vcAsW`**: at the table's words `AsW kb b`; **`HeapKsOff.vcAtAF`**: at `atAF kb hi`, `hi < 128`
    (P2-A64X's `GateAgA` reads; `¬ InVcpu K v (atAF …)` at `K.vcpus = Vc`, `InW` spelled out).
  * **`HeapKsOff.vcTyAs`**: `VcTy.ks`'s shape on the table (`VcW Vc b → 772352 ≤ o < 773376 → wa kb o ≠ b`, what
    `LayVb.facts` exports for the globals), with `kb + 788736 ≤ 2^64` (`EntryInvA.ksw`) and `VcOK.fit`.
  At an `EpochA` / `BootVb` typing state `σ` the inputs are `⟨PlaceA.ks, PlaceA.ksIn⟩ : HeapKsOff H (L.ksb σ)`,
  `BootVb`'s VCPU conjunct `∀ v ∈ Vc, H v = some (.other 12)` (`VcH`), `EntryInvA.ksw`, `UbA.vc.fit`.
* **Item 2, `ScAff` at a serial state.** It is a field of A64 P1's `BXI` (`XInv` → `ScExtra.aff`), so it holds at
  every state with `BXI`, in particular at `EntryInvA.bxi`'s state over `T = H.tcbs` (**`BXI.scAff`**); the bound
  SC is an SC of `Scs` (`ScExtra0.bound`, **`BXI.scAffSc`**). **`BXI.scAffTo`** carries it to any state agreeing
  with the `BXI` state on the TCBs' `SC` / `AFFINITY` words and the SCs' `CORE` words (`ScAff.keep`): the form
  `gateAgA` / `GateEpA`'s agreement with the epoch start gives at an entry state. No P1 fact is missing.
* **Item 3, `VcCap ∧ VcH` over one set across retype**, the set `VcKeptR H Vc lo hi ∪ NewVc …` of `UtEnd.vcHA`:
  * **`VcCap.keptR`**: `VcCap` at the reset form `VcKeptR` (MdbVcCap's owed form, handoff §107) when no slot's VCPU
    cap names a VCPU meeting the region.
  * **`UtEnd.vcFresh`**: a VCPU an `OS` cap names does not meet the creation's region: with no reset
    (`H1 = H`) by `UtEnd.hole`; at a reset by `ensure_no_children.noKey` (`RngKeyA.vcpu`) and `UtRV.rin`
    (S1aPoolOff's `UtEnd.poolFresh` argument at a `Vcpu` cap).
    (A64-S1A gen 19) The argument is now **`UtEnd.keyFresh`** (any `RngKeyA` cap whose base is a 4 KiB `other` object;
    S1aPtCap reads it at a `PageTable` cap); `vcFresh` is its `Vcpu` instance (statement unchanged).
  * **`UtEnd.vcCapH`**: both at the creation's end over the one set (MdbVcCap's `UtEnd.vc` at `VcKeptR`).
  * Tops **`untyped.decode.vcCapH`**, **`syscall.decode_invocation.untyped_vcCapH`**: `SysL` and
    `∃ Vc', VcCap st Vc' OS' s' ∧ VcH H' Vc'` from `VcCap st Vc OS s0 ∧ VcH H Vc`.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.poolOff`). Case facts used: S1aPlace's
`HeapKsOff` (ruled). No existing statement changed.
-/
import Fl4ProofsA64.P1.S1aUbRt
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {T Cs Ω Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

/-! ## Item 2: `ScAff` at a `BXI` state -/

/-- **`ScAff` at every `BXI` state** (`XInv`'s `ScExtra.aff`). -/
theorem BXI.scAff {s : S} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) : ScAff st T s := h.2.2.1.2.2.aff

/-- **A bound SC is an SC of `Scs`, on its thread's core** (`ScExtra0.bound`, `ScAff`). -/
theorem BXI.scAffSc {s : S} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) :
    ∀ t ∈ T, L.mem s (scA t) ≠ 0#u64 →
      L.mem s (scA t) ∈ Scs ∧ L.mem s (scCoreA (L.mem s (scA t))) = L.mem s (affA t) :=
  fun t ht h0 => ⟨(h.2.2.1.2.2.bound t ht h0).1, h.scAff t ht h0⟩

/-- **`ScAff` carried from a `BXI` state** to a state agreeing with it on the TCBs' `SC` / `AFFINITY` words and the
SCs' `CORE` words. -/
theorem BXI.scAffTo {σ s : S} (h : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac σ)
    (hsc : ∀ t ∈ T, L.mem s (scA t) = L.mem σ (scA t))
    (hco : ∀ c ∈ Scs, L.mem s (scCoreA c) = L.mem σ (scCoreA c))
    (haf : ∀ t ∈ T, L.mem s (affA t) = L.mem σ (affA t)) : ScAff st T s :=
  ScAff.keep h.scAff (fun t ht h0 => (h.scAffSc t ht h0).1) hsc hco haf

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Item 1: the ASID table off the VCPUs -/

/-- **No table byte is a byte of a VCPU** (module docstring). -/
theorem HeapKsOff.vcTabB {kb : U64} {Vc : Set U64} (hK : HeapKsOff H kb) (hV : VcH H Vc) :
    ∀ v ∈ Vc, ∀ b : U64, kb.val + 772352 ≤ b.val → b.val < kb.val + 773376 →
      ¬ (v.val ≤ b.val ∧ b.val < v.val + 4096) := by
  intro v hv b h1 h2 ⟨g1, g2⟩
  have e2 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have hk := hK.2 v 12 (hV v hv)
  rw [e2] at hk
  rcases hk with e | e | ⟨e1, e3⟩ | ⟨e1, e3⟩ <;> omega

/-- **No table word is in a VCPU** (`AsW` form). -/
theorem HeapKsOff.vcAsW {kb : U64} {Vc : Set U64} (hK : HeapKsOff H kb) (hV : VcH H Vc)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) : ∀ v ∈ Vc, ∀ b, AsW kb b → ¬ (v.val ≤ b.val ∧ b.val < v.val + 4096) := by
  rintro v hv b ⟨o, h1, h2, -, rfl⟩
  have e := wadd_val (x := kb) (y := o) (by omega)
  exact hK.vcTabB hV v hv _ (by omega) (by omega)

/-- **No table entry `atAF kb hi` is in a VCPU** (P2's `InVcpu` at `K.vcpus = Vc`, `InW` spelled out). -/
theorem HeapKsOff.vcAtAF {kb : U64} {Vc : Set U64} (hK : HeapKsOff H kb) (hV : VcH H Vc)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) :
    ∀ v ∈ Vc, ∀ hi : U64, hi.val < 128 → ¬ (v.val ≤ (atAF kb hi).val ∧ (atAF kb hi).val < v.val + 4096) :=
  fun v hv hi hhi => hK.vcAsW hV hkw v hv _ (asW_iff_atAF.2 ⟨hi, hhi, rfl⟩)

/-- **`VcTy.ks`'s shape on the table** (module docstring). -/
theorem HeapKsOff.vcTyAs {kb : U64} {Vc : Set U64} (hK : HeapKsOff H kb) (hV : VcH H Vc)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hfit : ∀ v ∈ Vc, v.val + 4096 ≤ 2 ^ 64) :
    ∀ b, VcW Vc b → ∀ o : U64, 772352 ≤ o.val → o.val < 773376 → wa kb o ≠ b := by
  rintro b ⟨v, hv, o', ho', -, rfl⟩ o h1 h2 e
  have g := hfit v hv
  have e1 := wadd_val (x := kb) (y := o) (by omega)
  have e2 := wadd_val (x := v) (y := o') (by omega)
  have e3 := congrArg UScalar.val e
  exact hK.vcTabB hV v hv (wa kb o) (by omega) (by omega) ⟨by omega, by omega⟩

/-! ## Item 3: `VcCap ∧ VcH` over one set across retype -/

/-- **`VcCap` at the reset form** `VcKeptR` (MdbVcCap's owed form). -/
theorem VcCap.keptR {Vc : Set U64} {lo hi : Nat} {s : S} (C : VcCap st Vc OS s)
    (hf : ∀ y ∈ OS, ∀ v, capA st s y = .Vcpu v → ¬ RegionD H lo hi v) : VcCap st (VcKeptR H Vc lo hi) OS s :=
  fun y hy v hc => ⟨C y hy v hc, hf y hy v hc⟩

section top
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 1000000 in
/-- (gen 19) **A range-key cap's object of an `OS` slot does not meet the creation's region** (`UtEnd.vcFresh`'s
argument for any `RngKeyA` cap whose base `v` is a 4 KiB `other` object; S1aPtCap's `UtEnd.ptFresh` reads it at a
`PageTable` cap). -/
theorem UtEnd.keyFresh {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    {y v : U64} {c : capability.Cap} (hy : y ∈ OS) (hc : capA st s0 y = c) (hk : RngKeyA c) (hpv : ptrA c = v)
    (hv : H v = some (.other 12)) :
    ¬ RegionD H lo hi v := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have e2 : (2 : Nat) ^ 12 = 4096 := by norm_num
  unfold RegionD MeetsR
  rw [hv]
  show ¬ ¬ (v.val + 2 ^ 12 ≤ lo ∨ hi ≤ v.val)
  rw [e2]
  rcases hR with rfl | ⟨hd, ⟨w, he⟩, rfl, rfl⟩
  · have g := U.hole v _ hv
    simp only [HKind.bits, Nat.reducePow] at g
    exact fun h => h g
  · subst hd
    obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
    cases w
    have hno := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 R.src R.cap he y hy
      (by rw [hc]; exact hk)
    rw [hc, hpv] at hno
    have hin := R.ur.rin R.src R.cap v _ hv
    simp only [HKind.bits, Nat.reducePow, MeetsR] at hin
    intro hm
    by_cases hm' : v.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ v.val
    · exact hm hm'
    · exact hno ⟨(hin hm').1, by have := (hin hm').2; omega⟩

/-- **A VCPU an `OS` cap names does not meet the creation's region** (module docstring). -/
theorem UtEnd.vcFresh {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    {y v : U64} (hy : y ∈ OS) (hc : capA st s0 y = .Vcpu v) (hv : H v = some (.other 12)) :
    ¬ RegionD H lo hi v :=
  UtEnd.keyFresh D P B hcap U hR hy hc (RngKeyA.vcpu v) (ptrA_vcpu v) hv

/-- **`VcCap ∧ VcH` at a creation's end over one set** (module docstring). -/
theorem UtEnd.vcCapH {U0 Ac Vc : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) :
    VcCap st (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) OS1 s' ∧
      VcH H' (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) :=
  ⟨UtEnd.vc (C.keptR fun y hy v hc => UtEnd.vcFresh D P B hcap U hR hy hc (hV v (C y hy v hc))) U,
    UtEnd.vcHA U X hW hV⟩

set_option maxHeartbeats 1000000 in
/-- **`untyped::decode` keeps `SysL` and carries `VcCap ∧ VcH` over one set** (module docstring). -/
theorem untyped.decode.vcCapH (hA : P0.ArchTotal ar) {U Ac Vc : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        ∃ Vc' : Set U64, VcCap st Vc' OS' s' ∧ VcH H' Vc' ⦄ :=
  untyped.decode.sysLZ hA D P B hcap hfm a lbl len buf
    (fun H' OS1 s' => ∃ Vc' : Set U64, VcCap st Vc' OS1 s' ∧ VcH H' Vc') ⟨Vc, C, hV⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ U X hW hR => ⟨_, UtEnd.vcCapH D P B hcap U X hW hR C hV⟩

/-- **The untyped arm of `decode_invocation` carries `VcCap ∧ VcH` over one set.** -/
theorem syscall.decode_invocation.untyped_vcCapH (hA : P0.ArchTotal ar) {U Ac Vc : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (C : VcCap st Vc OS s0) (hV : VcH H Vc) (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧
        ∃ Vc' : Set U64, VcCap st Vc' OS' s' ∧ VcH H' Vc' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.vcCapH hA D P B hcap hfm C hV a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
