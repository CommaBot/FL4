/-
P1 (aarch64, A64-S1A gen 3): **`PoolOff` across `untyped::decode`** (Architect ruling 03:36Z, item 1; the
S1a `PlaceA.poolNS` input over the retype arm; crates/fl4-core/src/untyped.rs).

Over a64 gen 136's S1aPoolRt (`untyped.decode.tabK`: no ASID-table word is written) and MdbLiveU's `sysLZ`:

* **`asid_table_keep`**: a step writing no `AsW` word keeps every table entry (`ksb` kept by `WritesIn`).
* **`pool_word_in`**: a pool entry word `pool + 8·(asid & 511)` lies in `[pool, pool + 4096)`.
* **`UtEnd.poolWQ`** (gen 8: renamed from `UtEnd.poolW`, a name a64 gen 143 now declares in MdbRtArm): a `PoolW`
  word of the decode's start, inside a 4 KiB pool object `q` that the grown heap keeps and that no new object meets,
  is a `PoolW` word at the creation's end over `H'` and the kept slots `OS1`:
  `om` (the pool object itself), `sg` (a frame object containing it is kept, so it was a frame word before
  (`UtEnd.ex` / `sub`), or new, which meets the pool), `os` (`UtEnd.os`), `ks` (`RegionOffNodes.ksb`, `UtEnd.ksb`).
* **`UtEnd.poolFresh`**: a named pool object of the decode's heap is kept and met by no new object. Kept: a
  kept object survives the growth; at a RAM reset, the childless source (`ensure_no_children.noKey`,
  `RngKeyA.ap`) has no pool inside its region. Off the new objects (`UtArgs.arithA`: they lie in
  `[p + fi', p + 2^sb)`, `fi' = 0` at a reset): without a reset `ValidUntypedA` puts every object off
  `[p + fi, p + 2^sb)`; with a reset `UtRV.rin` (`RegionIn`) puts an object meeting the region inside it, which the
  pool is not (`noKey`).
* Tops **`untyped.decode.poolOff`**, **`syscall.decode_invocation.untyped_poolOff`**: `SysL`, `PoolObj → PoolObj'`
  (S1aPoolRt's carrying, over the same `H'`) and `PoolObj ∧ PoolOff → PoolOff'` over `H'` and the returned `OS'`.
* (gen 9) Factored for S1aRtTop's joint retype top: **`noKey_pool`** (a named pool is off a childless source's
  region), **`UtX.poolH1`** (a named pool is a kept-heap object; `poolFresh` now reads it), **`PoolEnd`** (the creation
  end's pool facts, the `I` of `poolOff`) and **`PoolEnd.post`** (the top's assembly of `PoolObj` / `PoolOff` from
  `PoolEnd` and the kept table; `poolOff` now ends with it). No statement changed.

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `untyped.decode.poolObj`). Case facts used: MdbAsidA's
`PoolOff`, S1aPlace's `PoolObj`, MdbPoolN's `PoolNamed` (all ruled).
-/
import Fl4ProofsA64.P1.S1aPoolRt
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

/-- **A step writing no ASID-table word keeps every table entry.** -/
theorem asid_table_keep {s0 s' : S} (hW : WritesIn st s0 s' (fun b => ¬ AsW (L.ksb s0) b))
    (hal : ∀ i, Aligned (wa (L.ksb s0) (AtOff i))) (i : U64) :
    L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s0 (wa (L.ksb s0) (AtOff i)) := by
  rw [hW.1]
  exact hW.2.2 _ (hal i) fun h => h (asW_at _ i)

/-- **A pool entry word lies in the pool's 4 KiB.** -/
theorem pool_word_in {q : U64} (hfit : q.val + 4096 ≤ 2 ^ 64) (asid : U64) :
    q.val ≤ (wa q (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val ∧
      (wa q (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val < q.val + 4096 := by
  have h5 := and511 asid
  have hm := mul8_val h5
  rw [wadd_val (by rw [hm]; omega), hm]
  omega

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **A pool word at a creation's end** (module docstring). -/
theorem UtEnd.poolWQ {q : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hq : H' q = some (.other 12))
    (hnew : dev = false → ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k →
      (bjA aligned (zA nt.val us) j).val + 2 ^ k.bits ≤ q.val ∨ q.val + 4096 ≤ (bjA aligned (zA nt.val us) j).val)
    {b : U64} (hb : PoolW st H Cs OS s0 b) (h1 : q.val ≤ b.val) (h2 : b.val < q.val + 4096) :
    PoolW st H' Cs OS1 s' b where
  al := hb.al
  om := ⟨hb.al, q, _, hq, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), by
    unfold InObj; simp only [HKind.bits, Nat.reducePow]; exact ⟨h1, h2⟩⟩
  sg := by
    rintro ⟨-, q', k', hq', hk, hin⟩
    rcases U.ex q' k' hq' with h | ⟨hd, j, hj, rfl, hn⟩
    · exact hb.sg ⟨hb.al, q', k', U.sub _ _ h, hk, hin⟩
    · obtain ⟨g1, g2⟩ := hin
      rcases hnew hd j hj k' hn with g | g <;> omega
  os := fun y hy => hb.os y (U.os y hy)
  ks := RegionOffNodes.ksb U.ksb hb.ks

end ends

section top
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 9) **A named pool object is off a childless source's region** (`ensure_no_children.noKey`, `RngKeyA.ap`). -/
theorem noKey_pool {U0 Ac : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) {q : U64}
    (hn : ∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) :
    (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) → ¬ (p.val ≤ q.val ∧ q.val < p.val + 2 ^ sb.val) :=
  fun ⟨v, he⟩ => by
    have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
    obtain ⟨y, hy, b, hc⟩ := hn
    obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
    cases v
    have h := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 R.src R.cap he y hy
      (by rw [hc]; exact RngKeyA.ap q b)
    rwa [hc, ptrA_ap] at h

/-- (gen 9) **A named pool object is an object of the kept heap** (a RAM reset drops the region's objects only, and
the pool is off it, `noKey_pool`). -/
theorem UtX.poolH1 {U0 Ac : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    {dev : Bool} {ia ie : Nat} {H1 : Heap} {lo hi : Nat} {us : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (X : UtX H H1 lo hi us)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    {q : U64} (hn : ∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) (hq : H q = some (.other 12)) :
    H1 q = some (.other 12) := by
  rcases hR with rfl | ⟨-, he, rfl, rfl⟩
  · exact hq
  · rcases X.kept q _ hq with h1 | ⟨i1, i2⟩
    · exact h1
    · simp only [HKind.bits, Nat.reducePow] at i2
      exact absurd ⟨i1, by omega⟩ (noKey_pool D P B hcap hn he)

set_option maxHeartbeats 1000000 in
/-- **A named pool object is kept by the creation and met by no new object** (module docstring). -/
theorem UtEnd.poolFresh {U0 Ac : Set U64} {s0 s1 s' : S} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    {slot p sb fi : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64} {lo hi : Nat}
    {aligned nt us dest off win : U64} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U0 Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev))
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (X : UtX H H1 lo hi us)
    (hW : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hR : H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
      hi = p.val + 2 ^ sb.val))
    {q : U64} (hn : ∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) (hq : H q = some (.other 12)) :
    H' q = some (.other 12) ∧ (dev = false → ∀ j, j < win.val → ∀ k, newKind nt.val us.val = some k →
      (bjA aligned (zA nt.val us) j).val + 2 ^ k.bits ≤ q.val ∨
        q.val + 4096 ≤ (bjA aligned (zA nt.val us) j).val) := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hNK := noKey_pool D P B hcap hn
  refine ⟨U.grow q _ (X.poolH1 D P B hcap hR hn hq), fun hd j hj k hk => ?_⟩
  subst hd
  rcases hW with h0 | ⟨reset, hU⟩
  · omega
  obtain ⟨-, -, -, a1, a2, -⟩ := UtArgs.arithA R.ty R.ext R.cap R.utv hU
  obtain ⟨e1, e2⟩ := bj_facts hj (le_trans a2 U.A.pf)
  have hkb := newKind_bitsA hk U.A.hn X.us64
  have e3 : aligned.val ≤ (bjA aligned (zA nt.val us) j).val := by rw [e1]; exact Nat.le_add_right _ _
  rw [hkb]
  cases reset
  · rw [if_neg Bool.false_ne_true] at a1
    have g := R.stz.1.2.2.1 slot R.src p sb fi R.cap q _ hq
    simp only [HKind.bits, Nat.reducePow] at g
    omega
  · rw [if_pos rfl] at a1
    have e0 : (0#u64 : U64).val = 0 := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := id hU
    have hno := hNK (he.1 rfl)
    have hin := R.ur.rin R.src R.cap q _ hq
    simp only [HKind.bits, Nat.reducePow, MeetsR] at hin
    by_cases hm : q.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ q.val
    · omega
    · exact absurd ⟨(hin hm).1, by have := (hin hm).2; omega⟩ hno

variable (st) in
/-- (gen 9) **The pool facts a creation end hands over** (the `I` of the tops below and of S1aRtTop's joint top): a
named `other 12` pool object of the decode's heap stays one, and each `PoolW` word inside it stays one over the end's
heap `H'` and slots `O`. -/
def PoolEnd (H : Heap) (Cs OS : Set U64) (s0 : S) (H' : Heap) (O : Set U64) (s' : S) : Prop :=
  ∀ q, (∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) → H q = some (.other 12) →
    H' q = some (.other 12) ∧ ∀ b, PoolW st H Cs OS s0 b → q.val ≤ b.val → b.val < q.val + 4096 →
      PoolW st H' Cs O s' b

/-- (gen 9) **`PoolObj` and `PoolOff` from a creation end's `PoolEnd`** and the kept ASID table (`asid_table_keep`):
the S1aPoolOff assembly, factored out of `untyped.decode.poolOff` for S1aRtTop's joint top. -/
theorem PoolEnd.post {s0 s' : S} {H' : Heap} {O : Set U64}
    (hfit : ∀ q, H q = some (.other 12) → q.val + 4096 ≤ 2 ^ 64)
    (hm : ∀ i, L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s0 (wa (L.ksb s0) (AtOff i)))
    (hPN : PoolNamed st OS s0) (hI : PoolEnd st H Cs OS s0 H' O s') :
    (PoolObj st H s0 → PoolObj st H' s') ∧ (PoolObj st H s0 → PoolOff st H Cs OS s0 → PoolOff st H' Cs O s') := by
  have hent : ∀ i, PoolObj st H s0 → L.mem s0 (wa (L.ksb s0) (AtOff i)) ≠ 0#u64 →
      (∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool (L.mem s0 (wa (L.ksb s0) (AtOff i))) b) ∧
        H (L.mem s0 (wa (L.ksb s0) (AtOff i))) = some (.other 12) := fun i hPO hne => by
    have h0 := hPO i
    have hn := hPN i
    rw [vspace.asid_table.eq] at h0 hn
    exact ⟨(WP.spec_ok _).1 hn hne, (WP.spec_ok _).1 h0 hne⟩
  refine ⟨fun hPO i => ?_, fun hPO hOf i => ?_⟩ <;> rw [vspace.asid_table.eq, hm i] <;>
    refine (WP.spec_ok _).2 fun hne => ?_
  · obtain ⟨hn, hq⟩ := hent i hPO hne
    exact (hI _ hn hq).1
  · obtain ⟨hn, hq⟩ := hent i hPO hne
    intro asid
    have hw := hOf i
    rw [vspace.asid_table.eq] at hw
    obtain ⟨g1, g2⟩ := pool_word_in (hfit _ hq) asid
    exact (hI _ hn hq).2 _ ((WP.spec_ok _).1 hw hne asid) g1 g2

set_option maxHeartbeats 2000000 in
/-- **`untyped::decode` keeps `SysL` and carries `PoolObj` and `PoolOff`** (module docstring). -/
theorem untyped.decode.poolOff (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (PoolObj st H s0 → PoolObj st H' s') ∧
        (PoolObj st H s0 → PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s') ⦄ := by
  have hfit : ∀ q, H q = some (.other 12) → q.val + 4096 ≤ 2 ^ 64 := fun q hq => by
    have := P.heap.fits q _ hq
    simpa only [HKind.bits, Nat.reducePow] using this
  refine WP.spec_mono (WP.spec_and (untyped.decode.sysLZ hA D P B hcap hfm a lbl len buf
    (PoolEnd st H Cs OS s0) (by intro _ _ hq; exact ⟨hq, fun _ hb _ _ => hb⟩)
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win U X hW hR => by
      intro q hn hq
      obtain ⟨h1, h2⟩ := UtEnd.poolFresh D P B hcap U X hW hR hn hq
      exact ⟨h1, fun b hb g1 g2 => U.poolWQ h1 h2 hb g1 g2⟩)
    (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨H', OS', hS, hI⟩, hW⟩
  exact ⟨H', OS', hS, PoolEnd.post hfit (asid_table_keep hW fun i => hvr.al _ (Or.inr (asW_at _ i))) hPN hI⟩

/-- **The untyped arm of `decode_invocation` carries `PoolObj` and `PoolOff`** (as S1aPoolRt's `untyped_poolObj`). -/
theorem syscall.decode_invocation.untyped_poolOff (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc Ub Pt : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (a : A)
    (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ (PoolObj st H s0 → PoolObj st H' s') ∧
        (PoolObj st H s0 → PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s') ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.poolOff hA D P B hcap hfm hvr hPN a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
