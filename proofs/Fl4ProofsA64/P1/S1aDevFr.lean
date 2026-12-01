/-
P1 (aarch64, A64-S1A gen 34): **`DevFrAl` across the S1a step arms Retype and MakePool** (Architect ruling 00:44Z,
item 2: S1A's carried invariant behind a64's `ArmDecHyps.frAl`, G1).

* **`newCapA_devFr`**: a retype's new device `Frame` cap is of type 7 / 9 / 10 at the creation base, whose object size
  `zA` is at least 12 bits.
* **`UtEnd.devFr`** (at a creation's end over the kept slot set `OS1`: the source slot holds an `Untyped` cap, a
  destination slot a new cap at `bjA aligned z j` with `aligned % 2 ^ z = 0` by MdbUtV's `UtArgs.zalA` —
  `untyped.rs` `align_up(free_ref, obj_size)` — and `12 ≤ z`, every other slot its decode-state cap) and
  **`UtEnd.devFrN`** (over the grown slot set `OS1 ∪ NewSl …`, MdbGrowN's `CapInv.growN` / `UtEnd.freshN`, as
  S1aPtStep's `UtEnd.ptCapHG`).
* **`CapInv.poolEnd`** (a cap class holding of `AsidPool` and `Untyped` caps survives MakePool over `OffR`: the new
  pool cap, kept caps and untyped caps, a64's `makePoolLIEAt` cap clause and MdbPoolN's `PoolPost.capV`) and
  **`DevFrAl.poolEnd`** (its instance).

Not here (stop-first, handoff gen 34): `DevFrAl` across the `ArmQIAt` arms (incl. ASIDPool Assign) — `ArmQIAt`
exports a cap carry only for page-table caps (`PtSrc` / `PtCap`).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aPtStep
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs Rp Nt : Set U64}

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

theorem DevFrP.null : DevFrP .Null := fun _ _ _ _ _ _ _ e => by cases e

theorem DevFrP.ut (p b i : U64) (d : Bool) : DevFrP (.Untyped p b i d) := fun _ _ _ _ _ _ _ e => by cases e

theorem DevFrP.pool (p b : U64) : DevFrP (.AsidPool p b) := fun _ _ _ _ _ _ _ e => by cases e

/-- **A retype's new device frame cap** is at the creation base, of an object size of at least 12 bits. -/
theorem newCapA_devFr {n : Nat} (hn : n < 15) {base us ptr rights x3 x4 : U64} {size : capability.FrameSize}
    {dev x1 x2 : Bool} (h : newCapA n base us dev = .Frame ptr size rights true x1 x2 x3 x4) :
    ptr = base ∧ 12 ≤ (zA n us).val := by
  interval_cases n <;> simp [newCapA] at h <;> obtain ⟨rfl, -⟩ := h <;> exact ⟨rfl, by simp [zA]⟩

section rt
variable {ia ie : Nat}

/-- **`DevFrAl` at a creation's end over the kept slots** (module docstring). -/
theorem UtEnd.devFr {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (C0 : DevFrAl st OS s0) : DevFrAl st OS1 s' := by
  intro x hx
  by_cases hxs : x = slot
  · subst hxs
    obtain ⟨nfi, hc⟩ := U.E.src
    rw [hc]; exact DevFrP.ut _ _ _ _
  by_cases hw : ∃ j, j < win.val ∧ x = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [U.E.new j hj]
    intro q sz r m e a v hc
    obtain ⟨rfl, hz⟩ := newCapA_devFr U.A.hn hc
    rcases hW with h0 | ⟨_, hU⟩
    · omega
    have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
    obtain ⟨ha, -⟩ := UtArgs.zalA R.ty R.ext R.cap R.utv hU
    have hfit := U.A.aw
    have hpf := U.A.pf
    rw [(bj_facts (aligned := aligned) (z := zA nt.val us) hj (by omega)).1]
    have d1 : 4096 ∣ 2 ^ (zA nt.val us).val := by
      have := Nat.pow_dvd_pow 2 hz
      norm_num at this
      exact this
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (d1.trans (Nat.dvd_of_mod_eq_zero ha)) (d1.mul_left j))
  · have hk : capA st s' x = capA st s0 x := by
      rw [U.E.keep x hx hxs (fun j hj e => hw ⟨j, hj, e⟩), U.k1 x hx hxs]
    rw [hk]
    exact C0 x (U.os x hx)

/-- **`DevFrAl` at a creation's end over the grown slot set** (module docstring). -/
theorem UtEnd.devFrN {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (C0 : DevFrAl st OS s0) : DevFrAl st (OS1 ∪ NewSl dev nt us aligned win) s' := by
  have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact B.ly.ksw
  exact CapInv.growN (P := DevFrP) (UtEnd.devFr D P B hcap U hW C0) DevFrP.null (U.freshN X hk)

end rt

/-! ## MakePool -/

/-- **A cap class holding of `AsidPool` and `Untyped` caps survives MakePool over `OffR`** (module docstring). -/
theorem CapInv.poolEnd {Q : capability.Cap → Prop} {s s' : S} {x v p sb i base : U64}
    (Pp : PoolPost st H OS s s' x v p sb i base)
    (hk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (hP : ∀ b, Q (.AsidPool p b)) (hU : ∀ p' b' i' d', Q (.Untyped p' b' i' d'))
    (C : CapInv st Q OS s) : CapInv st Q (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
  intro y hy
  by_cases hyv : y = v
  · subst hyv
    rw [Pp.capV]
    exact hP _
  · rcases hk y hy hyv with e | ⟨p', b', i', d', e⟩
    · rw [e]; exact C y hy.1
    · rw [e]; exact hU _ _ _ _

/-- **MakePool keeps `DevFrAl` over `OffR`.** -/
theorem DevFrAl.poolEnd {s s' : S} {x v p sb i base : U64} (Pp : PoolPost st H OS s s' x v p sb i base)
    (hk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (C : DevFrAl st OS s) : DevFrAl st (OffR p.val (p.val + 2 ^ sb.val) OS) s' :=
  CapInv.poolEnd Pp hk (DevFrP.pool p) DevFrP.ut C

end ST
end R
end W7

end

end Fl4ProofsA64.P1
