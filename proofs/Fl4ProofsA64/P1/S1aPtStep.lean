/-
P1 (aarch64, A64-S1A gen 21): **the page-table column across the S1a step arms Retype and MakePool** (Architect ruling
16:30Z, item 1: `S1aPtCol`'s `PtCap` + `PtHG` threaded into S1aStep's `S1aStep` post; `HiCap511` deferred).

* **Moved here from S1aPtCol (statements unchanged)**, so that S1aStep can state its post with them: `PtHG`,
  `HiCap511`, `S1aPtCol`, `PtHG.ofVcH`, `PtHG.mono`, `PtHG.fit`, `HiCap511.invoked`, `HiCap511.keep`,
  `HiCap511.ofNoHv`.
* **`PtHG`** along a heap that grows (**`PtHG.grow`**), over a union (**`PtHG.union`**), and at the reset form
  **`PtOffR Pt lo hi`** (the tables of `Pt` off `[lo, hi)`): **`PtHG.offR`** (every object kept or inside the hole,
  MdbLiveU's `UtX.kept`; a table off the hole cannot lie in an object inside it). **`PtCap.offR`** (`PtCap` at
  `PtOffR` when no page-table cap of `OS` names a table meeting the region).
* **Freshness of the capped tables**: **`PtCap.offNC`** (a childless RAM untyped's region `[p, p + 2^sb)` holds no
  capped table: MdbUt's `cdt.ensure_no_children.noKey` at the `RngKeyA` page-table cap, and the table's enclosing
  `other` object meets the region only inside it, MdbUtV's `UtRV.rin`; S1aEpoch's `UtEnd.keyFresh` argument at
  `PtHG`), **`UtEnd.ptOff`** (at a creation's end: the region is the hole of the kept heap `U.hole`, or the childless
  reset region by `PtCap.offNC`).
* **Retype**: **`UtEnd.ptCapHG`**: at a creation's end, `PtCap` over the grown slot set `OS1 ∪ NewSl …` (S1aPtCap's
  `UtEnd.pt` at `PtOffR`, MdbGrowN's `CapInv.growN` / `UtEnd.freshN`, as S1aRtCol's `UtEnd.vcCapHN`) and `PtHG H'`
  over the one set `PtOffR Pt lo hi ∪ NewPt …` (the new tables by S1aPtCap's `UtEnd.ptHA` at `∅`).
  Top **`syscall.decode_invocation.untyped_s1aRtVPt`**: S1aRtV's `untyped.decode.s1aRtVJ` with that hook, i.e.
  `S1aRtVAt`'s body and `∃ Pt', PtCap ∧ PtHG` at the one `(H', OS')`.
* **MakePool**: **`PtCap.poolEnd`** (over `OffR`: the new pool cap, kept caps and untyped caps; a64's
  `makePoolLIEAt` cap clause and MdbPoolN's `PoolPost.capV`), **`PtHG.poolEnd`** (same `Pt`: an enclosing object
  meeting the 4 KiB region lies inside it, so it is the table at `p` itself, which the pool heap makes `other 12`;
  S1aPoolEnd's `VcH` argument). Top **`syscall.decode_invocation.makePool_s1aPt`**: S1aPoolEnd's
  `makePool_s1aEnd` post with `PtCap ∧ PtHG` at the pool end.

`HiCap511` is not carried by these arms (handoff gen 21): a retype's new `HighVSpace` caps need `init_high_vspace`'s
entry-511 write, MakePool / ASIDPool Assign a footprint of their writes off the roots' `+ 4088` words.

(gen 33, Architect 00:25Z, G1) **`DevFrP`** / **`DevFrAl st OS s`** (`CapInv`: every device `Frame` cap of an `OS` slot
is aligned to its size, with a 4 KiB projection for a64's `ArmDecHyps.frAl`), **`DevFrAl.invoked`**, **`DevFrAl.empty`**
(null slots, `w0`). Its preservation across the S1a steps (Retype: `untyped.rs` `align_up(free_ref, obj_size)`) is
gen-34 work.

(gen 34, Architect ruling H1) **`PtHG`'s body gains `p % 4096 = 0` per table** (the `ArmDecHyps.ptCap` alignment);
`PtHG.ofVcH` takes `HeapOK H` (`HeapOK.align` at 12 bits); `mono` / `grow` / `union` / `offR` / `poolEnd` carry the
conjunct; Retype's new tables by **`UtEnd.newPtAl`** (MdbUtV's `UtArgs.zalA`: `align_up` to 12 bits for type 11).

(gen 39, Architect ruling L1: `NewPt` with type-14 roots) **`PtHG.keyOffNC`** / **`UtEnd.keyOff`** (the freshness
arguments of `PtCap.offNC` / `UtEnd.ptOff` at one range-keyed cap naming a table of `Pt`; those two are now their
instances, statements unchanged), **`UtEnd.bjAl`** (a creation base at an object size of at least 12 bits is 4 KiB
aligned; `UtEnd.newPtAl` and S1aDevFr's `UtEnd.devFr` read it), **`UtEnd.newPtH`** (a new type-11 / type-14 object is
`other 12` / `other 13`; `UtEnd.ptCapHG`'s heap side).

Named premises: none. Case facts: none new.
-/
import Fl4ProofsA64.P1.S1aPtCap
import Fl4ProofsA64.P1.S1aRtV
import Fl4ProofsA64.P1.S1aPoolEnd
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Pt : Set U64}

/-! ## The clauses (moved from S1aPtCol) -/

/-- **Every table of `Pt` is 4 KiB aligned and lies inside one `other` heap object** (module docstring; the
generalised `PtH`; the alignment conjunct: gen 34, Architect ruling H1). -/
def PtHG (H : Heap) (Pt : Set U64) : Prop :=
  ∀ p ∈ Pt, p.val % 4096 = 0 ∧ ∃ q z, H q = some (.other z) ∧ q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z

variable (st) in
/-- **A `HighVSpace` cap's root has a table descriptor at entry 511** (module docstring). -/
def HiCap511 (OS : Set U64) (s : S) : Prop :=
  ∀ y ∈ OS, ∀ p m a, capA st s y = .HighVSpace p m a → (L.mem s (wa p 4088#u64) &&& 3#u64) = 3#u64

variable (st) in
/-- **The S1a page-table column** (module docstring; beside `S1aArmCol`). -/
structure S1aPtCol (H : Heap) (OS Pt : Set U64) (s : S) : Prop where
  cap : PtCap st Pt OS s
  ph : PtHG H Pt
  hi : HiCap511 st OS s

/-- The gen-19 `PtH` (`VcH H Pt`: every table a 4 KiB `other` object, aligned by `HeapOK.align`) is a `PtHG`. -/
theorem PtHG.ofVcH (hH : HeapOK H) (h : VcH H Pt) : PtHG H Pt := fun p hp => by
  have ha := hH.align p _ (h p hp)
  simp only [HKind.bits] at ha
  exact ⟨by norm_num at ha; exact ha, p, 12, h p hp, le_refl _, by norm_num⟩

theorem PtHG.mono {Pt' : Set U64} (hs : Pt' ⊆ Pt) (h : PtHG H Pt) : PtHG H Pt' := fun p hp => h p (hs hp)

/-- **No table of `Pt` wraps** (`HeapOK.fits` on the enclosing object). -/
theorem PtHG.fit (hH : HeapOK H) (h : PtHG H Pt) : ∀ p ∈ Pt, p.val + 4096 ≤ 2 ^ 64 := fun p hp => by
  obtain ⟨-, q, z, hq, -, h2⟩ := h p hp
  have hf := hH.fits q _ hq
  simp only [HKind.bits] at hf
  omega

/-- The root of an `OS` slot's `HighVSpace` cap has a table descriptor at entry 511. -/
theorem HiCap511.invoked {s : S} (h : HiCap511 st OS s) {slot : U64} (hx : slot ∈ OS) {p : U64} {m : Bool} {a : U64}
    (hcap : obj.Slot.cap st slot s = ok (.HighVSpace p m a)) : (L.mem s (wa p 4088#u64) &&& 3#u64) = 3#u64 :=
  h slot hx p m a (okinj ((capA_eq s slot).symm.trans hcap))

/-- **`HiCap511` along a step keeping the `OS` caps and their `HighVSpace` roots' `+ 4088` words.** -/
theorem HiCap511.keep {s s' : S} (h : HiCap511 st OS s) (hc : ∀ y ∈ OS, capA st s' y = capA st s y)
    (hm : ∀ y ∈ OS, ∀ p m a, capA st s y = .HighVSpace p m a → L.mem s' (wa p 4088#u64) = L.mem s (wa p 4088#u64)) :
    HiCap511 st OS s' := fun y hy p m a e => by
  rw [hc y hy] at e
  rw [hm y hy p m a e]
  exact h y hy p m a e

/-- **No `HighVSpace` cap in `OS`** (null boot slots). -/
theorem HiCap511.ofNoHv {s : S} (h : ∀ y ∈ OS, ∀ p m a, capA st s y ≠ .HighVSpace p m a) : HiCap511 st OS s :=
  fun y hy p m a e => absurd e (h y hy p m a)

/-! ## Device-frame alignment -/

/-- A device frame is aligned to its frame size (l4v `valid_cap`'s `cap_aligned`). -/
def DevFrP (c : capability.Cap) : Prop :=
  ∀ p sz r m e a v, c = .Frame p sz r true m e a v →
    ∀ bits : U64, sz.bits = ok bits → p.val % 2 ^ bits.val = 0

/-- Device-frame alignment implies the 4 KiB alignment used by the decoder. -/
theorem DevFrP.aligned4K {c : capability.Cap} (h : DevFrP c) {p r a v : U64}
    {sz : capability.FrameSize} {m e : Bool} (hc : c = .Frame p sz r true m e a v) :
    p.val % 4096 = 0 := by
  obtain ⟨bits, hb⟩ : ∃ bits : U64, sz.bits = ok bits := by cases sz <;> exact ⟨_, rfl⟩
  have enough : 12 ≤ bits.val := by
    cases sz <;> simp only [capability.FrameSize.bits] at hb <;> rw [← okinj hb] <;> decide
  have divides : 4096 ∣ (2 : Nat) ^ bits.val := Nat.pow_dvd_pow 2 enough
  exact Nat.mod_eq_zero_of_dvd (divides.trans (Nat.dvd_of_mod_eq_zero (h p sz r m e a v hc bits hb)))

variable (st) in
/-- Every device frame cap in `OS` is aligned to its size.
`untyped.rs` retypes device frames at `align_up(free_ref, obj_size)`. -/
def DevFrAl (OS : Set U64) (s : S) : Prop := CapInv st DevFrP OS s

/-- Frame-size alignment at the invoked slot. -/
theorem DevFrAl.invoked {s : S} (h : DevFrAl st OS s) {slot : U64} (hx : slot ∈ OS) {cap : capability.Cap}
    (hcap : obj.Slot.cap st slot s = ok cap) : DevFrP cap := by
  have e : capA st s slot = cap := okinj ((capA_eq s slot).symm.trans hcap)
  rw [← e]
  exact h slot hx

/-- **Null `OS` slots** (`w0`). -/
theorem DevFrAl.empty {s : S} (h : ∀ x ∈ OS, capA st s x = .Null) : DevFrAl st OS s :=
  CapInv.empty (fun _ _ _ _ _ _ _ e => by cases e) h

/-! ## `PtHG` along heap changes -/

/-- `PtHG` along a heap that grows. -/
theorem PtHG.grow {H' : Heap} (h : PtHG H Pt) (hg : ∀ q k, H q = some k → H' q = some k) : PtHG H' Pt :=
  fun p hp => let ⟨ha, q, z, hq, g⟩ := h p hp; ⟨ha, q, z, hg _ _ hq, g⟩

theorem PtHG.union {Pt' : Set U64} (h : PtHG H Pt) (h' : PtHG H Pt') : PtHG H (Pt ∪ Pt') := by
  rintro p (hp | hp)
  · exact h p hp
  · exact h' p hp

/-- The tables of `Pt` off the region `[lo, hi)` (the reset form of a page-table set). -/
def PtOffR (Pt : Set U64) (lo hi : Nat) : Set U64 := {p | p ∈ Pt ∧ (p.val + 4096 ≤ lo ∨ hi ≤ p.val)}

/-- **`PtHG` at the reset form**: every object kept or inside the hole `[lo, hi)` (`UtX.kept`'s shape). -/
theorem PtHG.offR {H1 : Heap} {lo hi : Nat} (h : PtHG H Pt)
    (hk : ∀ q k, H q = some k → H1 q = some k ∨ (lo ≤ q.val ∧ q.val + 2 ^ k.bits ≤ hi)) :
    PtHG H1 (PtOffR Pt lo hi) := by
  rintro p ⟨hp, ho⟩
  obtain ⟨ha, q, z, hq, g1, g2⟩ := h p hp
  rcases hk q _ hq with h1 | ⟨i1, i2⟩
  · exact ⟨ha, q, z, h1, g1, g2⟩
  · exfalso
    simp only [HKind.bits] at i2
    generalize (2 : Nat) ^ z = Z at i2 g2
    omega

/-- **`PtCap` at the reset form** `PtOffR` when no page-table cap of `OS` names a table meeting the region. -/
theorem PtCap.offR {lo hi : Nat} {s : S} (C : PtCap st Pt OS s)
    (hf : ∀ y ∈ OS, ∀ p m a v, capA st s y = .PageTable p m a v → p.val + 4096 ≤ lo ∨ hi ≤ p.val) :
    PtCap st (PtOffR Pt lo hi) OS s :=
  fun y hy p m a v hc => ⟨C y hy p m a v hc, hf y hy p m a v hc⟩

/-! ## Freshness of the capped tables -/

section fresh
variable {ia ie : Nat}

/-- (gen 39) **A childless RAM untyped's region holds no capped table, at any range-keyed cap naming a table of `Pt`**
(`PtCap.offNC`'s argument at one cap). -/
theorem PtHG.keyOffNC {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x p sb fi : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (hcx : capA st s x = .Untyped p sb fi false)
    (he : cdt.ensure_no_children st s x = ok (core.result.Result.Ok ())) (hG : PtHG H Pt) {y t : U64}
    (hy : y ∈ OS) (hk : RngKeyA (capA st s y)) (hpt : ptrA (capA st s y) = t) (ht : t ∈ Pt) :
    t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
  obtain ⟨-, q, z, hq, g1, g2⟩ := hG t ht
  obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
  have hno := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 hx hcx he y hy hk
  rw [hpt] at hno
  have hin := B.sys.ur.rin hx hcx q _ hq
  simp only [HKind.bits, MeetsR] at hin
  generalize (2 : Nat) ^ z = Z at hin g2
  generalize (2 : Nat) ^ sb.val = W at hin hno ⊢
  by_cases hm : q.val + Z ≤ p.val ∨ p.val + W ≤ q.val
  · omega
  · have := hin hm
    omega

/-- **A childless RAM untyped's region holds no capped table** (module docstring). -/
theorem PtCap.offNC {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot x p sb fi : U64}
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (hcx : capA st s x = .Untyped p sb fi false)
    (he : cdt.ensure_no_children st s x = ok (core.result.Result.Ok ())) (C : PtCap st Pt OS s) (hG : PtHG H Pt) :
    ∀ y ∈ OS, ∀ t m a v, capA st s y = .PageTable t m a v → t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val := by
  intro y hy t m a v hc
  exact PtHG.keyOffNC P B hx hcx he hG hy (by rw [hc]; exact RngKeyA.pt t m a v) (by rw [hc, ptrA_pt])
    (C y hy t m a v hc)

/-- (gen 39) **At a creation's end no range-keyed cap's table of `Pt` meets the region** (`UtEnd.ptOff`'s argument
at one cap). -/
theorem UtEnd.keyOff {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (hG : PtHG H Pt) {y t : U64} (hy : y ∈ OS) (hk : RngKeyA (capA st s0 y)) (hpt : ptrA (capA st s0 y) = t)
    (ht : t ∈ Pt) : t.val + 4096 ≤ lo ∨ hi ≤ t.val := by
  rcases hR with rfl | ⟨hd, ⟨w, he⟩, rfl, rfl⟩
  · obtain ⟨-, q, z, hq, g1, g2⟩ := hG t ht
    have g := U.hole q _ hq
    simp only [HKind.bits] at g
    generalize (2 : Nat) ^ z = Z at g g2
    omega
  · subst hd
    cases w
    have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
    exact PtHG.keyOffNC P B R.src R.cap he hG hy hk hpt ht

/-- **At a creation's end no capped table meets the region** (module docstring). -/
theorem UtEnd.ptOff {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (C : PtCap st Pt OS s0) (hG : PtHG H Pt) :
    ∀ y ∈ OS, ∀ t m a v, capA st s0 y = .PageTable t m a v → t.val + 4096 ≤ lo ∨ hi ≤ t.val := by
  intro y hy t m a v hc
  exact UtEnd.keyOff D P B hcap U hR hG hy (by rw [hc]; exact RngKeyA.pt t m a v) (by rw [hc, ptrA_pt])
    (C y hy t m a v hc)

end fresh

/-! ## Retype -/

section rt
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat}

/-- Each object in a Retype batch is aligned to the full object size. -/
theorem UtEnd.bjAligned {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev reset : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) {j : Nat} (hj : j < win.val) :
    (bjA aligned (zA nt.val us) j).val % 2 ^ (zA nt.val us).val = 0 := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  obtain ⟨ha, -⟩ := UtArgs.zalA R.ty R.ext R.cap R.utv hU
  have hfit := U.A.aw
  have hpf := U.A.pf
  rw [(bj_facts (aligned := aligned) (z := zA nt.val us) hj (by omega)).1]
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_add (Nat.dvd_of_mod_eq_zero ha) ((dvd_refl _).mul_left j))

/-- (gen 39) **A creation base at an object size of at least 12 bits is 4 KiB aligned** (`UtArgs.zalA`: `align_up` to
the object size). -/
theorem UtEnd.bjAl {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev reset : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hU : UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) {j : Nat} (hj : j < win.val)
    (hz : 12 ≤ (zA nt.val us).val) : (bjA aligned (zA nt.val us) j).val % 4096 = 0 := by
  have divides : 4096 ∣ (2 : Nat) ^ (zA nt.val us).val := Nat.pow_dvd_pow 2 hz
  exact Nat.mod_eq_zero_of_dvd
    (divides.trans (Nat.dvd_of_mod_eq_zero (UtEnd.bjAligned D P B hcap U hU hj)))

/-- **A retype's new page tables are 4 KiB aligned** (gen 34; `UtArgs.zalA`: `align_up` to the object size, 12 bits
for type 11). -/
theorem UtEnd.newPtAl {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    ∀ v ∈ NewPt nt aligned us win, v.val % 4096 = 0 := by
  rintro v ⟨h11, j, hj, rfl⟩
  rcases hW with h0 | ⟨_, hU⟩
  · omega
  exact UtEnd.bjAl D P B hcap U hU hj (by rcases h11 with h | h <;> rw [h] <;> simp [zA])

/-- (gen 39) **A retype's new type-11 / type-14 object is an `other` object of at least 12 bits at its base**
(`UtEnd.hn` at `newKind`: `other 12` / `other 13`). -/
theorem UtEnd.newPtH {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) :
    ∀ v ∈ NewPt nt aligned us win, ∃ z, 12 ≤ z ∧ H' v = some (.other z) := by
  rintro v ⟨h11, j, hj, rfl⟩
  rcases hW with h0 | ⟨_, hU⟩
  · omega
  have hd : dev = false := by
    cases dev
    · rfl
    · exfalso
      rcases h11 with h' | h' <;> rcases UtArgs.devK hU with h | h | h | h <;> omega
  rcases h11 with h | h
  · exact ⟨12, le_refl _, U.hn hd j hj _ (by rw [h]; simp [newKind])⟩
  · exact ⟨13, by norm_num, U.hn hd j hj _ (by rw [h]; simp [newKind])⟩

/-- **`PtCap ∧ PtHG` at a creation's end over the grown slot set** (module docstring). -/
theorem UtEnd.ptCapHG {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    (C : PtCap st Pt OS s0) (hG : PtHG H Pt) :
    PtCap st (PtOffR Pt lo hi ∪ NewPt nt aligned us win) (OS1 ∪ NewSl dev nt us aligned win) s' ∧
      PtHG H' (PtOffR Pt lo hi ∪ NewPt nt aligned us win) := by
  have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact B.ly.ksw
  refine ⟨CapInv.growN (P := PtCapP _) (UtEnd.pt (C.offR (UtEnd.ptOff D P B hcap U hR C hG)) U) (PtCapP.null _)
    (U.freshN X hk), PtHG.union ((hG.offR X.kept).grow U.grow) fun v hv =>
      let ⟨z, hz, hv'⟩ := UtEnd.newPtH U hW v hv
      ⟨UtEnd.newPtAl D P B hcap U hW v hv, v, z, hv', le_refl _, by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) hz
        norm_num at this
        omega⟩⟩

/-- **The untyped arm of `decode_invocation`: S1aRtV's joint post with `PtCap ∧ PtHG` at the one `(H', OS')`**
(module docstring). -/
theorem syscall.decode_invocation.untyped_s1aRtVPt (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub' Pq Vc Ub : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub' (L.ksb s0) Pq) (hPN : PoolNamed st OS s0)
    (C : S1aArmCol st H Cs OS Vc Ub s0) (K : S1aCapCol st H OS Ub s0) (hal : ∀ b ∈ Ub, Aligned b)
    (hVC : VcCap st Vc OS s0) (Cp : PtCap st Pt OS s0 ∧ PtHG H Pt) (a : A) (lbl len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' Vn Vc'' Pt' : Set U64), ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' ∧ TabKeep st s0 s' ∧
        Vc'' ⊆ Vc ∪ Vn ∧ VcCap st Vc'' OS' s' ∧ S1aArmCol st H' Cs OS' Vc'' Ub s' ∧ S1aCapCol st H' OS' Ub s' ∧
        PtCap st Pt' OS' s' ∧ PtHG H' Pt' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact WP.spec_mono (untyped.decode.s1aRtVJ hA D P B Y hcap hfm hvr hPN C K hal hVC a lbl len buf
    (fun H' O s' => ∃ Pt' : Set U64, PtCap st Pt' O s' ∧ PtHG H' Pt') ⟨Pt, Cp⟩
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ E X hw hp => ⟨_, UtEnd.ptCapHG D P B hcap E X hw hp Cp.1 Cp.2⟩)
    fun _ ⟨H', OS', Vn, Vc'', ⟨h1, h2, h3, h4, h5, h6⟩, Pt', h7, h8⟩ =>
      ⟨H', OS', Vn, Vc'', Pt', h1, h2, h3, h4, h5, h6, h7, h8⟩

end rt

/-! ## MakePool -/

section pool
variable {A : Type _} {ar : machine.Arch A} {ia ie : Nat} {U Ac : Set U64}

/-- **MakePool keeps `PtCap` over `OffR`** (module docstring). -/
theorem PtCap.poolEnd {s s' : S} {x v p sb i base : U64} (Pp : PoolPost st H OS s s' x v p sb i base)
    (hk : ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, y ≠ v →
      capA st s' y = capA st s y ∨ ∃ p' b' i' d', capA st s' y = .Untyped p' b' i' d')
    (C : PtCap st Pt OS s) : PtCap st Pt (OffR p.val (p.val + 2 ^ sb.val) OS) s' := by
  intro y hy
  by_cases hyv : y = v
  · subst hyv
    rw [Pp.capV]
    intro _ _ _ _ e
    cases e
  · rcases hk y hy hyv with e | ⟨p', b', i', d', e⟩
    · rw [e]; exact C y hy.1
    · rw [e]; exact PtCapP.ut _ _ _ _ _

/-- **MakePool keeps `PtHG` at the same `Pt`** (module docstring). -/
theorem PtHG.poolEnd {s : S} {x p sb fi : U64} (B : SysL st H Cs OS ia ie s) (hx : x ∈ OS)
    (hcx : capA st s x = .Untyped p sb fi false) (hsb : sb = fl4_abi.consts.bits.ASID_POOL) (h : PtHG H Pt) :
    PtHG (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val) Pt := by
  have h12 : sb.val = 12 := by rw [hsb]; first | rfl | decide | simp [fl4_abi.consts.bits.ASID_POOL]
  have e4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  have hRin := B.sys.ur.rin hx hcx
  intro t ht
  obtain ⟨ha, q, z, hq, g1, g2⟩ := h t ht
  by_cases hD : RegionD H p.val (p.val + 2 ^ sb.val) q
  · obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hD
    simp only [HKind.bits, h12, e4] at i2
    generalize (2 : Nat) ^ z = Z at i2 g2
    refine ⟨ha, p, 12, (Heap.add_of_mem (N := (· = p)) (kd := .other sb.val) rfl).trans (by rw [h12]), by omega, ?_⟩
    rw [e4]
    omega
  · have hqp : q ≠ p := by
      rintro rfl
      apply hD
      simp only [RegionD, hq, Option.elim, MeetsR, HKind.bits]
      have := @Nat.one_le_two_pow z
      have := @Nat.one_le_two_pow sb.val
      omega
    exact ⟨ha, q, z, (Heap.add_of_not (N := (· = p)) (kd := .other sb.val) hqp).trans ((Heap.drop_of_not hD).trans hq),
      g1, g2⟩

variable {OS Vc Ub : Set U64}

/-- **The MakePool arm to the S1a column and `PtCap ∧ PtHG` at its end** (module docstring; a64's
`makePoolLIEAt`). -/
theorem syscall.decode_invocation.makePool_s1aPt {Vq Uq Pq : Set U64} {s : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s .AsidControl extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vq Uq (L.ksb s) Pq)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (C : S1aArmCol st H Cs OS Vc Ub s) (Kc : S1aCapCol st H OS Ub s) (hal : ∀ b ∈ Ub, Aligned b)
    (Cp : PtCap st Pt OS s ∧ PtHG H Pt) (a : A)
    {lbl : U64} (hl : lbl = fl4_abi.label.ARMASIDControlMakePool) (len : U64) (blk call don fp : Bool)
    (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot .AsidControl blk call don fp buf extra ⦃ r s' _ =>
      s' = s ∨ ∃ (H' : Heap) (OS' : Set U64), ArmQIEnd st H Cs OS Vq ia ie s H' OS' s' ∧
        S1aArmCol st H' Cs OS' Vc Ub s' ∧ PtCap st Pt OS' s' ∧ PtHG H' Pt ⦄ :=
  WP.spec_mono (syscall.decode_invocation.makePoolLIEAt D P B Y hvr hSC a hl len blk call don fp buf)
    fun r h => by
      obtain ⟨_, s', _⟩ := r
      rcases h with ⟨e, -⟩ | ⟨x, hx, -, p, sb, fi, hcx, hsb, he, v, i, base, Pp, E, hk⟩
      · exact Or.inl e
      · exact Or.inr ⟨_, _, E, S1aArmCol.poolEnd P B hvr C Kc hal hx hcx hsb he Pp E, PtCap.poolEnd Pp hk Cp.1,
          PtHG.poolEnd B hx hcx hsb Cp.2⟩

end pool

end ST
end R
end W7

end

end Fl4ProofsA64.P1
