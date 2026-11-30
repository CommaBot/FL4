/-
P1 (aarch64, gen 143, item 2): **the retype arm (`untyped::decode`) to the `ArmQI` facts**, with the table frame
`TabKeep` (MdbTabKeep).

**Finding: `ArmQI` at one `Vc` is false for a VCPU retype.** `ArmQI`'s `VcCap Vc OS s0 → VcCap Vc OS' s` keeps the
ghost VCPU set. A retype of type 12 (`ArmVcpu`, objects.rs `create_object`) writes `Vcpu b` caps whose bases `b`
(MdbVcCap's `NewVc`) lie in the untyped's free region. No VCPU of `Vc` lies there, so the new caps name VCPUs outside
`Vc`. The retype's post therefore grows the set: **`ArmQIV st H Cs OS ia ie s0 s`** is `ArmQI`'s body with a set
`Vn` of new VCPUs. Each `v ∈ Vn` is an `other 12` object of the grown heap (`UtEnd.hn`; a device retype makes no
VCPU, `UtArgs.devK`). `VcCap` holds over `V ∪ Vn` for every `V`. **`ArmQIV.armQI`** gives `ArmQI` at `Vc ∪ Vn`. No
new invariant field or case fact; `ArmQI` is unchanged.

* At a creation end (MdbRtBlk's `untyped.decode.blkI` hook), over the grown slot set `OS1 ∪ NewSl …`:
  * **`UtEnd.vcN`**: `VcCap` (MdbVcCap's `UtEnd.vc`, the new slots null by `UtEnd.freshN`); `NewVc` are new
    `other 12` objects.
  * **`UtEnd.poolW`**: a `PoolW` word inside a kept `other 12` object stays one over the grown heap and slots. It is
    off the new frame-kind objects and the new slots, which lie in the window inside the hole (`whR`, `bj_facts`,
    `newKind_bitsA`). Its `Ω` object is the kept one, and `ks` reads the base only.
  * **`UtEnd.apFwd`** / **`UtEnd.apBack`**: the `AsidPool` caps of `OS` are kept at `OS1` (a non-null decode slot is
    kept, `nn`; the source and the destinations do not hold one, `dn0`). A grown slot holding one held it at the start
    (the new slots are null, the destinations hold `newCapA`, never an `AsidPool`).
  * As in S1aPoolRt's `poolObj`, a table entry's pool (`PoolObj`) stays a kept object. At a RAM reset the childless
    source (`ensure_no_children.noKey`) has no `AsidPool` cap into its region.
* No ASID-table word is written (S1aPoolRt's `untyped.decode.tabK`), so `TabKeep` holds (`TabKeep.ofW`). The retype
  writes the table nowhere, and only MakePool (the `AsidControl` arm) does.
* Tops: **`untyped.decode.armQIV`** and **`syscall.decode_invocation.untyped_armQIV`**, posting
  `ArmQIV ∧ TabKeep`.

(gen 147, Architect 09:13Z, ruling (b)) **The end-state hook factored**, so A64-S1A shares one `(H', OS', Vn)`
across the retype in a single `blkI` call: **`RtArmI`** (the hook predicate), **`RtArmI.init`** (`blkI`'s `hI0`),
**`UtEnd.rtArmI`** (`blkI`'s `hI`, the former lambda), **`ArmQIVAt`** (`ArmQIV`'s body at explicit `(H', OS', Vn)`;
**`ArmQIVAt.toV`**), **`RtArmI.fin`** (the former end: the hook, `SysL`, `BlkOK` and `TabKeep` at the end give
`∃ Vn, ArmQIVAt` at the same `(H', OS')`). `untyped.decode.armQIV`'s body now uses them (statement unchanged).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `blkI`). Case facts: none new. The tops read the ruled
`PoolNamed` (MdbPoolN) and `PoolObj` (S1aPlace) at the decode's start, as S1aPoolRt's `poolObj` reads `PoolNamed`.
They are needed for `PoolOff`: a RAM reset drops the region's objects, and only the named pool object is known to
survive.
-/
import Fl4ProofsA64.P1.MdbRtBlk
import Fl4ProofsA64.P1.MdbArmTab
import Fl4ProofsA64.P1.MdbVcCap
import Fl4ProofsA64.P1.MdbLiveS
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

/-- **`ArmQI`'s body with a grown VCPU set** (module docstring): `Vn` are new `other 12` objects of the end heap
and `VcCap` holds over `V ∪ Vn`. -/
def ArmQIV (st : machine.Store S) [L : LawfulStore st] (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s0 s : S) :
    Prop :=
  ∃ (H' : Heap) (OS' Vn : Set U64), SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s) ∧
    (∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn) OS' s) ∧ (∀ v ∈ Vn, H' v = some (.other 12)) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s) ∧
    (PoolNamed st OS s0 → PoolIdx st OS s0 → PoolIdx st OS' s)

/-- **`ArmQIV` gives `ArmQI` at `Vc ∪ Vn`.** -/
theorem ArmQIV.armQI {ia ie : Nat} {s0 s : S} (h : ArmQIV st H Cs OS ia ie s0 s) (Vc : Set U64) :
    ∃ Vn : Set U64, ArmQI st H Cs OS (Vc ∪ Vn) ia ie s0 s := by
  obtain ⟨H', OS', Vn, h1, h2, h3, h4, -, h6, h7, h8⟩ := h
  refine ⟨Vn, H', OS', h1, h2, h3, fun hv => ?_, h6, h7, h8⟩
  have e := h4 (Vc ∪ Vn) hv
  rwa [Set.union_assoc, Set.union_self] at e

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

/-- **The VCPU caps at a creation's end** (module docstring). -/
theorem UtEnd.vcN {extra : Aeneas.Std.Array obj.Slot 3#usize} {fi : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us)
    (hw : win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win)
    (hksw : (L.ksb s0).val + 788736 ≤ 2 ^ 64) :
    (∀ v ∈ NewVc nt aligned us win, H' v = some (.other 12)) ∧
      ∀ V, VcCap st V OS s0 → VcCap st (V ∪ NewVc nt aligned us win) (OS1 ∪ NewSl dev nt us aligned win) s' := by
  refine ⟨?_, fun V C0 => ?_⟩
  · rintro v ⟨h12, j, hj, rfl⟩
    have hd : dev = false := by
      cases hd : dev
      · rfl
      · exfalso
        rcases hw with h | ⟨reset, hU⟩
        · omega
        · subst hd
          rcases UtArgs.devK hU with h | h | h | h <;> omega
    exact U.hn hd j hj _ (by rw [h12]; simp [newKind])
  · have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact hksw
    exact CapInv.growN (P := VcCapP (V ∪ NewVc nt aligned us win)) (UtEnd.vc C0 U) (VcCapP.null _)
      (U.freshN X hk)

/-- **A pool word stays a `PoolW` word over the grown heap and slots** (module docstring). -/
theorem UtEnd.poolW (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us) {q b : U64} (hq1 : H1 q = some (.other 12)) (w : PoolW st H Cs OS s0 b)
    (hb1 : q.val ≤ b.val) (hb2 : b.val < q.val + 4096) :
    PoolW st H' Cs (OS1 ∪ NewSl dev nt us aligned win) s' b := by
  have hk : L.ksb s' = L.ksb s0 := U.E.fr.1.trans U.w1.1
  have hh : q.val + 4096 ≤ lo ∨ hi ≤ q.val := by
    have := U.hole q _ hq1; simpa [HKind.bits] using this
  have hpf := U.A.pf
  have haw := U.A.aw
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  refine ⟨w.al, ⟨w.al, q, .other 12, U.grow q _ hq1, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), hb1, ?_⟩, ?_, ?_,
    RegionOffNodes.ksb hk w.ks⟩
  · show b.val < q.val + 2 ^ 12
    omega
  · rintro ⟨-, r, k, hr, hk', hin⟩
    rcases U.ex r k hr with h1 | ⟨hd, j, hj, rfl, hn⟩
    · exact w.sg (Heap.frame_sub U.sub ⟨w.al, r, k, h1, hk', hin⟩)
    · obtain ⟨hv, hle⟩ := bj_facts hj hfit
      have hbits := newKind_bitsA hn U.A.hn X.us64
      obtain ⟨wl, wh⟩ := U.whR hd
      obtain ⟨i1, i2⟩ := hin
      rw [hbits] at i2
      omega
  · rintro y (hy | ⟨hd, j, hj, i, hi, hyv⟩) ⟨g1, g2⟩
    · exact w.os y (U.os y hy) ⟨g1, g2⟩
    · obtain ⟨hv, hle⟩ := bj_facts hj hfit
      obtain ⟨wl, wh⟩ := U.whR hd
      have hy32 : y.val + 32 ≤ (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val := by
        rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
        · have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
          rw [hz, show (2 : Nat) ^ 12 = 4096 by norm_num]; omega
        · have hz : (zA nt.val us).val = us.val + 5 := by
            rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; have := X.us64; omega
          have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
          rw [hz, hP]
          have : (i + 1) * 32 ≤ 2 ^ us.val * 32 := Nat.mul_le_mul_right _ hi
          omega
      omega

/-- **The `AsidPool` caps of `OS` are kept** (module docstring). -/
theorem UtEnd.apFwd {fi : U64} (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (hsc : capA st s0 slot = .Untyped p sb fi dev) {y q b : U64} (hy : y ∈ OS)
    (hc : capA st s0 y = .AsidPool q b) : y ∈ OS1 ∧ capA st s' y = .AsidPool q b := by
  have hy1 : y ∈ OS1 := U.nn y hy (by rw [hc]; exact fun h => by cases h)
  have hne : y ≠ slot := by rintro rfl; rw [hsc] at hc; cases hc
  have hnd : ∀ j, j < win.val → y ≠ djA dest off j := by
    rintro j hj rfl; rw [U.A.dn0 j hj] at hc; cases hc
  refine ⟨hy1, ?_⟩
  rw [U.E.keep y hy1 hne hnd, U.k1 y hy1 hne]
  exact hc

/-- `newCapA` is never an `AsidPool` cap. -/
theorem newCapA_ne_ap {n : Nat} (hn : n < 15) (base us : U64) (d : Bool) (q b : U64) :
    newCapA n base us d ≠ .AsidPool q b := by
  intro h
  interval_cases n <;> simp [newCapA] at h

/-- **A grown slot's `AsidPool` cap was held at the start** (module docstring). -/
theorem UtEnd.apBack (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us) (hksw : (L.ksb s0).val + 788736 ≤ 2 ^ 64) :
    ∀ y ∈ OS1 ∪ NewSl dev nt us aligned win, ∀ q b, capA st s' y = .AsidPool q b →
      ∃ y0 ∈ OS, capA st s0 y0 = .AsidPool q b := by
  have hk : (L.ksb s').val + 788736 ≤ 2 ^ 64 := by rw [U.E.fr.1.trans U.w1.1]; exact hksw
  rintro y (hy | hy) q b hc
  · have hne : y ≠ slot := by
      rintro rfl; obtain ⟨nfi, hs⟩ := U.E.src; rw [hs] at hc; cases hc
    have hnd : ∀ j, j < win.val → y ≠ djA dest off j := by
      rintro j hj rfl; rw [U.E.new j hj] at hc; exact newCapA_ne_ap U.A.hn _ _ _ _ _ hc
    rw [U.E.keep y hy hne hnd, U.k1 y hy hne] at hc
    exact ⟨y, U.os y hy, hc⟩
  · rw [(U.freshN X hk).null y hy] at hc; cases hc

end ends

/-! ## The end-state hook, factored (gen 147, Architect 09:13Z, ruling (b)) -/

section hook
variable {ia ie : Nat}

variable (st) in
/-- (gen 147) **`armQIV`'s end-state hook** (module docstring): the predicate `untyped.decode.armQIV` passes to
MdbRtBlk's `untyped.decode.blkI` at the end heap `H'` and slots `O` — `SymL`, a set `Vn` of new `other 12` objects
with `VcCap` over `V ∪ Vn`, the `PoolW` words of the held pools kept, the `AsidPool` caps kept both ways. A caller
(A64-S1A) conjoins its own facts to it in one `blkI` call, so one `(H', OS', Vn)` serves both. -/
def RtArmI (H : Heap) (Cs OS : Set U64) (s0 : S) (H' : Heap) (O : Set U64) (s' : S) : Prop :=
  SymL st H' Cs s' ∧
    (∃ Vn : Set U64, (∀ v ∈ Vn, H' v = some (.other 12)) ∧ ∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn) O s') ∧
    (∀ q, (∃ y ∈ OS, ∃ b, capA st s0 y = .AsidPool q b) → H q = some (.other 12) →
      ∀ b, PoolW st H Cs OS s0 b → q.val ≤ b.val → b.val < q.val + 4096 → PoolW st H' Cs O s' b) ∧
    (∀ y ∈ OS, ∀ q b, capA st s0 y = .AsidPool q b → ∃ y' ∈ O, capA st s' y' = .AsidPool q b) ∧
    (∀ y ∈ O, ∀ q b, capA st s' y = .AsidPool q b → ∃ y0 ∈ OS, capA st s0 y0 = .AsidPool q b)

/-- (gen 147) **The hook at the decode's start** (`blkI`'s `hI0`). -/
theorem RtArmI.init {s0 : S} (Y : SymL st H Cs s0) : RtArmI st H Cs OS s0 H OS s0 :=
  ⟨Y, ⟨∅, fun _ h => absurd h (Set.notMem_empty _), fun V h => by rw [Set.union_empty]; exact h⟩,
    fun _ _ _ _ w _ _ => w, fun y hy _ _ h => ⟨y, hy, h⟩, fun y hy _ _ h => ⟨y, hy, h⟩⟩

/-- (gen 147) **The hook at every creation end** (`blkI`'s `hI`; `armQIV`'s former lambda, moved). -/
theorem UtEnd.rtArmI {U Ac : Set U64} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64}
    {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) :
    ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        RtArmI st H Cs OS s0 H' (OS1 ∪ NewSl dev nt us aligned win) s' := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hksw := B.ly.ksw
  intro H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp
  refine ⟨sym_end R Y B.ly E, ⟨NewVc nt aligned us win, (E.vcN X hw hksw).1, (E.vcN X hw hksw).2⟩, ?_,
    fun y hy q b hc => ⟨y, Or.inl (E.apFwd R.cap hy hc).1, (E.apFwd R.cap hy hc).2⟩, E.apBack X hksw⟩
  rintro q ⟨y, hy, b, hc⟩ hq b' w h1 h2
  have hq1 : H1 q = some (.other 12) := by
    rcases hp with rfl | ⟨rfl, ⟨v, he⟩, rfl, rfl⟩
    · exact hq
    · rcases X.kept q _ hq with g | ⟨i1, i2⟩
      · exact g
      · exfalso
        obtain ⟨G0, par0, hT0, -, -⟩ := B.sys.stz.1.1.tree
        cases v
        have hno := cdt.ensure_no_children.noKey P.os hT0.utRangeOrd B.sys.stz.1.2.1 R.src R.cap he
        have h := hno y hy (by rw [hc]; exact RngKeyA.ap q b)
        rw [hc, ptrA_ap] at h
        simp only [HKind.bits, Nat.reducePow] at i2
        exact h ⟨i1, by omega⟩
  exact E.poolW X hq1 w h1 h2

variable (st) in
/-- (gen 147) **`ArmQIV`'s body at explicit `(H', OS', Vn)`** (`ArmQIV` is its existential, `ArmQIVAt.toV`). -/
def ArmQIVAt (H : Heap) (Cs OS : Set U64) (ia ie : Nat) (s0 : S) (H' : Heap) (OS' Vn : Set U64) (s : S) : Prop :=
  SysL st H' Cs OS' ia ie s ∧ SymL st H' Cs s ∧
    (∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s) ∧
    (∀ V, VcCap st V OS s0 → VcCap st (V ∪ Vn) OS' s) ∧ (∀ v ∈ Vn, H' v = some (.other 12)) ∧
    (PoolOff st H Cs OS s0 → PoolOff st H' Cs OS' s) ∧ (PoolNamed st OS s0 → PoolNamed st OS' s) ∧
    (PoolNamed st OS s0 → PoolIdx st OS s0 → PoolIdx st OS' s)

theorem ArmQIVAt.toV {s0 s : S} {H' : Heap} {OS' Vn : Set U64} (h : ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s) :
    ArmQIV st H Cs OS ia ie s0 s :=
  ⟨H', OS', Vn, h⟩

/-- (gen 147) **From the hook at the end to `ArmQIV`'s body at the same `(H', OS')`** (`armQIV`'s former end,
moved): `PoolOff` / `PoolNamed` / `PoolIdx` from the ruled `PoolNamed` and `PoolObj` at the start, the table kept. -/
theorem RtArmI.fin {s0 s' : S} {H' : Heap} {OS' : Set U64} (hH : HeapOK H) (hPN : PoolNamed st OS s0)
    (hPB : PoolObj st H s0) (B' : SysL st H' Cs OS' ia ie s')
    (hb' : ∃ Ac', BlkOK st H'.tcbs Cs H'.omega H' H'.frame H'.replies H'.scs H'.ntfns H'.scBits Ac' s')
    (I : RtArmI st H Cs OS s0 H' OS' s') (tk : TabKeep st s0 s') :
    ∃ Vn, ArmQIVAt st H Cs OS ia ie s0 H' OS' Vn s' := by
  obtain ⟨Y', ⟨Vn, hVn, hVc⟩, hPW, hF, hBk⟩ := I
  refine ⟨Vn, B', Y', hb', hVc, hVn, fun hPO j => ?_, fun hPN' j => ?_, fun _ hPI => ?_⟩
  · have h0 := hPO j
    have hn := hPN j
    have hb := hPB j
    rw [vspace.asid_table.eq] at h0 hn hb ⊢
    rw [tk.2 j]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have w := (WP.spec_ok _).1 h0 hne asid
    have hq := (WP.spec_ok _).1 hb hne
    have hy := (WP.spec_ok _).1 hn hne
    have hf : (L.mem s0 (wa (L.ksb s0) (AtOff j))).val + 4096 ≤ 2 ^ 64 := by
      have := hH.fits _ _ hq; simpa [HKind.bits] using this
    have h5 := and511 asid
    have hm := mul8_val h5
    have hv : (wa (L.mem s0 (wa (L.ksb s0) (AtOff j))) (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val =
        (L.mem s0 (wa (L.ksb s0) (AtOff j))).val + (asid &&& 511#u64).val * 8 := by
      rw [wa_val, hm]; exact Nat.mod_eq_of_lt (by omega)
    exact hPW _ hy hq _ w (by omega) (by omega)
  · have h0 := hPN' j
    rw [vspace.asid_table.eq] at h0 ⊢
    rw [tk.2 j]
    refine (WP.spec_ok _).2 fun hne => ?_
    obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
    obtain ⟨z, hz, hz'⟩ := hF y hy _ b hcy
    exact ⟨z, hz, b, hz'⟩
  · refine PoolIdx.of_frame tk.1 (fun j => Or.inl ?_) hBk hPI
    have e := tk.2 j
    rw [tk.1] at e
    exact e

end hook

/-! ## The tops -/

section top
variable {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **`untyped::decode` to `ArmQIV ∧ TabKeep`** (module docstring). -/
theorem untyped.decode.armQIV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub Pt : Set U64} {Z : U64 → Nat} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (hPB : PoolObj st H s0)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ArmQIV st H Cs OS ia ie s0 s' ∧ TabKeep st s0 s' ⦄ := by
  refine WP.spec_mono (WP.spec_and (untyped.decode.blkI hA D P B hcap hfm a lbl len buf
    (RtArmI st H Cs OS s0) (RtArmI.init Y) (UtEnd.rtArmI D P B Y hcap))
    (untyped.decode.tabK hA D P B hcap hfm hvr a lbl len buf)) ?_
  rintro ⟨r, s', a'⟩ ⟨⟨H', OS', B', hb', hI⟩, hW⟩
  have tk : TabKeep st s0 s' := TabKeep.ofW hvr hW fun _ h => h
  obtain ⟨Vn, h⟩ := RtArmI.fin P.heap hPN hPB B' hb' hI tk
  exact ⟨h.toV, tk⟩

/-- **The untyped arm of `decode_invocation` to `ArmQIV ∧ TabKeep`** (`untyped.decode.armQIV`). -/
theorem syscall.decode_invocation.untyped_armQIV (hA : P0.ArchTotal ar) {U Ac Sg Scs Vc' Ub Pt : Set U64}
    {Z : U64 → Nat} {s0 : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0) (Y : SymL st H Cs s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0)
    (hvr : VrOK H.omega Sg Scs Z OS Vc' Ub (L.ksb s0) Pt) (hPN : PoolNamed st OS s0) (hPB : PoolObj st H s0)
    (a : A) (lbl len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s0 a lbl len slot (.Untyped p sb fi dev) blk call don fp buf extra ⦃ r s' _ =>
      ArmQIV st H Cs OS ia ie s0 s' ∧ TabKeep st s0 s' ⦄ := by
  unfold syscall.decode_invocation
  step with sched.cur_thread.spec as ⟨ct, _⟩
  exact untyped.decode.armQIV hA D P B Y hcap hfm hvr hPN hPB a lbl len buf

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
