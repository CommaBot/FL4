/-
P1 (aarch64, gen 133): **the S1a case facts `HeapKsOff` and `SlotPlaced` across `untyped::decode`** (Architect ruling
of gen 133, item 3: the owed retype preservation of the gen-132 S1a facts; crates/fl4-core/src/untyped.rs).

Every creation end of MdbLiveU's `untyped.decode.sysLX` hands over `UtEnd` and (gen 133) `UtX`: the decode's heap
objects kept or inside the reset's hole, the user size bound.

* **`UtEnd.heapKsOff`** (gen 136: both clauses of the restated body): a kept object by the decode's `HeapKsOff`
  (`UtEnd.sub`); a new object (RAM only,
  `UtEnd.ex`) lies in the source untyped's region (`CrtA.pa` / `aw`, `bj_facts`, size `newKind_bitsA` under
  `UtX.us64`), which MdbUZD's `KsOffA` keeps off the state block.
* **`UtEnd.slotPlaced`**: a kept slot (`UtEnd.os`) lies in an object of the decode's heap; that object is kept
  (`UtX.kept`; were it inside the hole, so would the slot be, against `UtEnd.off`) and survives the growth
  (`UtEnd.grow`).
* Tops **`untyped.decode.s1a`** (`SysL ∧ SymL`, as MdbLiveS's `untyped.decode.symL`, carrying `HeapKsOff` and
  `SlotPlaced`) and **`syscall.decode_invocation.untyped_s1a`**.

Not here (gen-133 handoff): `NtOffU` across a notification retype needs the user words off the source region (no
fact relates `U` to the untyped regions: the same gap as `UserOK`'s 16-byte clause on retype); `PoolObj` across a RAM
reset needs the table words kept by the reset and the creation frames, and an entry's pool off the dropped region.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.symL`). Case facts: S1aPlace's
`HeapKsOff`, `SlotPlaced` (ruled gen 132).
-/
import Fl4ProofsA64.P1.S1aKeep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **`HeapKsOff` at a creation's end** (module docstring). -/
theorem UtEnd.heapKsOff {kb : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hks : dev = false → kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val) (h : HeapKsOff H kb) :
    HeapKsOff H' kb := by
  have off : ∀ q k, H' q = some k → H q = some k ∨ (q.val + 2 ^ k.bits ≤ kb.val ∨ kb.val + 788736 ≤ q.val) := by
    intro q k hq
    rcases U.ex q k hq with h1 | ⟨hd, j, hj, rfl, hk⟩
    · exact Or.inl (U.sub q k h1)
    right
    have hb := newKind_bitsA hk U.A.hn X.us64
    have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := le_trans U.A.aw U.A.pf
    obtain ⟨e1, e2⟩ := bj_facts hj hfit
    have e3 : aligned.val ≤ (bjA aligned (zA nt.val us) j).val := by rw [e1]; exact Nat.le_add_right _ _
    have g1 := hks hd
    have g2 := U.A.pa
    have g3 := U.A.aw
    rw [hb]
    omega
  refine ⟨fun q k hq hk => ?_, fun q z hq => ?_⟩
  · rcases off q k hq with h1 | h1
    · exact h.1 q k h1 hk
    · exact h1
  · rcases off q _ hq with h1 | h1
    · exact h.2 q z h1
    · simp only [HKind.bits] at h1
      rcases h1 with g | g
      · exact Or.inl g
      · exact Or.inr (Or.inl g)

/-- **`SlotPlaced` at a creation's end** (module docstring). -/
theorem UtEnd.slotPlaced
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (h : SlotPlaced H OS) : SlotPlaced H' OS1 := by
  intro x hx
  obtain ⟨h32, q, k, hq, h1, h2, h3, h4⟩ := h x (U.os x hx)
  rcases X.kept q k hq with hq1 | ⟨i1, i2⟩
  · exact ⟨h32, q, k, U.grow q k hq1, h1, h2, h3, h4⟩
  · exact absurd ⟨by omega, by omega⟩ (U.off x hx)

/-- A creation's end keeps the state block's base. -/
theorem UtEnd.ksb (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) :
    L.ksb s' = L.ksb s0 :=
  U.E.fr.1.trans U.w1.1

end ends

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` keeps `SysL ∧ SymL` and carries `HeapKsOff`, `SlotPlaced`** (module docstring; MdbLiveU's
`sysLX` with `I := SymL ∧ …`, the `SymL` part by MdbLiveS's `sym_end`). -/
theorem untyped.decode.s1a (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ∧
        (HeapKsOff H (L.ksb s0) → HeapKsOff H' (L.ksb s')) ∧ (SlotPlaced H OS → SlotPlaced H' OS') ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hks : dev = false → (L.ksb s0).val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s0).val := fun hd => by
    subst hd
    exact (R.stz.2.2 slot R.src p sb fi R.cap).2
  exact untyped.decode.sysLX hA D P B hcap hfm a lbl len buf
    (fun H' OS' s' => SymL st H' Cs s' ∧ (HeapKsOff H (L.ksb s0) → HeapKsOff H' (L.ksb s')) ∧
      (SlotPlaced H OS → SlotPlaced H' OS')) ⟨Y, id, id⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X => ⟨sym_end R Y B.ly E,
      fun h => by rw [E.ksb]; exact E.heapKsOff X hks h, fun h => E.slotPlaced X h⟩

/-- **The untyped arm of `decode_invocation` carries `HeapKsOff`, `SlotPlaced`** (as MdbLiveS's `untyped_symL`). -/
theorem syscall.decode_invocation.untyped_s1a (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ SymL st H' Cs s' ∧
        (HeapKsOff H (L.ksb s0) → HeapKsOff H' (L.ksb s')) ∧ (SlotPlaced H OS → SlotPlaced H' OS') ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.s1a hA D P B Y hcap hfm a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
