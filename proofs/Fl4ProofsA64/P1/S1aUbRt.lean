/-
P1 (aarch64, A64-S1A gen 3): **S1b's `UbA.nt` / `UbA.pool` across retype and MakePool, and `UtEnd.vcH` without
side hypotheses** (Architect ruling 03:36Z, item 3, over a64 gen 137's R3 `UtEnd.hn` and R1 `UserOffFr`).

* **`UtEnd.vcHA`**: S1aVcH's `UtEnd.vcH` with `hHn := UtEnd.hn` (R3) and `hd12` from the creation's `UtArgs`
  (`UtArgs.dev12`; with no new object, `win = 0`, there is no new VCPU). The kept part is S1aVcH's
  `UtEnd.vcKept`.
* **`UbA.nt`** (`NtOffU H Ub`) across `untyped::decode`: **`untyped.decode.ntOffUb`**. It is S1aUser's
  `untyped.decode.ntOffU` at `Uw := Ub`. Its `UserOffUt st OS Ub s0` comes from R1's `UserOffFr` and `UbFr` at the
  entry (S1aFrW's `UserOffFr.toUb`, by antitonicity). MakePool adds no notification (S1aKeep's `NtOffU.poolH`).
* **`UbA.pool`** in the table form **`UbPoolT st Ub s`**: `Ub` is off every nonzero ASID-table entry's 4 KiB.
  **`UbPoolT.set`** gives S1b's field at `Pp := PoolSet st Pp s` (`InW p 4096` spelled out). How it is carried:
  * **`UbPoolT.keep`**: any step writing no table word (`untyped.decode.tabK`); top
    **`untyped.decode.ubPoolT`**.
  * **`PoolPost.ubPool`**: MakePool. The old entries are kept. The new entry is the source untyped's region,
    which `Ub` is off. That fact comes from **`UserOffFr.offNoCh`**: `UserOffUt`(ii) at the childless source
    (`UserOffUt.noCh`) over `UserOffFr.toUb`.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.ntOffU`). Case facts used: S1aUser's
`UserOffUt` at R1's `FrameWords` (`UserOffFr`, ruled 03:36Z), MdbNHO's `UbFr` at the entry (the ruling's entry
fact), S1aPlace's `NtOffU`. `UbPoolT` is no new fact: it is S1b's ruled `UbA.pool` over the table's entries.
-/
import Fl4ProofsA64.P1.S1aFrW
import Fl4ProofsA64.P1.S1aPoolOff
import Fl4ProofsA64.P1.S1aVcH
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-- **`UtEnd.vcH` without side hypotheses** (module docstring). -/
theorem UtEnd.vcHA {Vc : Set U64} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat} {s0 s1 s' : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (h : VcH H Vc) : VcH H' (VcKeptR H Vc lo hi ∪ NewVc nt aligned us win) := by
  rintro v (hk | ⟨h12, j, hj, rfl⟩)
  · exact UtEnd.vcKept U X h v hk
  · rcases hW with h0 | ⟨_, hU⟩
    · omega
    · exact U.hn (UtArgs.dev12 hU h12) j hj _ (by rw [h12]; simp [newKind])

/-- **`UbA.pool` over the ASID table** (module docstring): `Ub` is off every nonzero entry's 4 KiB. -/
def UbPoolT (st : machine.Store S) [L : LawfulStore st] (Ub : Set U64) (s : S) : Prop :=
  ∀ i, L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64 → ∀ b ∈ Ub,
    ¬ ((L.mem s (wa (L.ksb s) (AtOff i))).val ≤ b.val ∧ b.val < (L.mem s (wa (L.ksb s) (AtOff i))).val + 4096)

/-- **S1b's `UbA.pool` at the pool set** `PoolSet st Pp s`. -/
theorem UbPoolT.set {Ub Pp : Set U64} {s : S} (h : UbPoolT st Ub s) :
    ∀ p ∈ PoolSet st Pp s, ∀ b ∈ Ub, ¬ (p.val ≤ b.val ∧ b.val < p.val + 4096) := by
  rintro p ⟨-, o, h1, h2, h8, rfl, hne⟩
  obtain ⟨i, rfl⟩ := atOff_of_off h1 h2 h8
  exact h i hne

/-- **`UbPoolT` across a step writing no table word.** -/
theorem UbPoolT.keep {Ub : Set U64} {s0 s' : S} (hW : WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b))
    (hal : ∀ i, Aligned (wa (L.ksb s0) (AtOff i))) (h : UbPoolT st Ub s0) : UbPoolT st Ub s' := by
  intro i
  rw [asid_table_keep hW hal i]
  exact h i

/-- **`UbPoolT` across MakePool** (module docstring): the new entry is the source's 4 KiB region. -/
theorem PoolPost.ubPool {Ub : Set U64} {s0 s : S} {x v p sb i base : U64}
    (Pp : PoolPost st H OS s0 s x v p sb i base) (hsb : sb.val = 12)
    (hp : ∀ b ∈ Ub, ¬ (p.val ≤ b.val ∧ b.val < p.val + 2 ^ sb.val)) (h : UbPoolT st Ub s0) : UbPoolT st Ub s := by
  intro j
  rw [Pp.ksb]
  by_cases e : AtOff j = AtOff i
  · rw [e, Pp.tabI]
    intro _ b hb
    have h4 : (2 : Nat) ^ sb.val = 4096 := by rw [hsb]; norm_num
    rw [← h4]
    exact hp b hb
  · rw [Pp.tab j e]
    exact h j

/-- **`Ub` is off a childless RAM untyped's region** under R1's `UserOffFr` and `UbFr` at the entry. -/
theorem UserOffFr.offNoCh {T Ω Sg Ub : Set U64} (hO : OSOK T Ω Sg OS) {s : S} (hF : UserOffFr st OS s)
    (hU : UbFr st OS Ub s) (hal : ∀ b ∈ Ub, Aligned b) (hR : UtRev st OS s) {u p b i : U64} (hu : u ∈ OS)
    (hc : capA st s u = .Untyped p b i false) (he : cdt.ensure_no_children st s u = ok (core.result.Result.Ok ())) :
    ∀ w ∈ Ub, ¬ (p.val ≤ w.val ∧ w.val < p.val + 2 ^ b.val) :=
  UserOffUt.noCh hO (hF.toUb hU hal) hR hu hc he

section top
variable {A : Type _} {ar : machine.Arch A}

/-- **`untyped::decode` carries `UbA.nt`** (`NtOffU H Ub`) under R1's `UserOffFr` and `UbFr` at its start. -/
theorem untyped.decode.ntOffUb (hA : P0.ArchTotal ar) {U Ac Ub : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (hF : UserOffFr st OS s0) (hU : UbFr st OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (NtOffU H Ub → NtOffU H' Ub) ⦄ :=
  untyped.decode.ntOffU hA D P B hcap hfm a lbl len buf (hF.toUb hU hal)

set_option maxHeartbeats 1000000 in
/-- **`untyped::decode` carries `UbA.pool`** (`UbPoolT`; the table words are not written, `untyped.decode.tabK`). -/
theorem untyped.decode.ubPoolT (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (a : A) (lbl len buf : U64) {Uw : Set U64} :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      UbPoolT st Uw s0 → UbPoolT st Uw s' ⦄ :=
  WP.spec_mono (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf) (by
    rintro ⟨r, s', a'⟩ hW
    exact UbPoolT.keep hW fun i => hvr.al _ (Or.inr (asW_at _ i)))

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
