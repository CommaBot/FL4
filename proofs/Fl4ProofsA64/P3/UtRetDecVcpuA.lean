/-
P3 (aarch64, A64-P3 Untyped W3, closure item E): **a TCB made by the untyped decode has no VCPU**, through the reset
path too, and paired with A64 P1's `UtEnd` (lead 01:35Z).

* `utRetype_vcpu0_crtA`: `utRetype_vcpu0A` from P1's creation-start record `CrtP`.
* `utCrt_threadA`: a thread cap in a slot that was null at the creation's start is a new TCB (`CrtE`).
* **`utDecode_vcpuA`**: after `untyped::decode` (with or without reset, at every exit), every thread cap in a slot of
  `OS` that was null at the decode's start names a TCB whose VCPU word is 0. Under a reset the slot is asked to lie off
  the untyped's region.
* **`utEnd_vcpu0A`**: with `UtEnd`'s destinations, every new TCB's VCPU word is 0.

`utDecode_vcpuA`'s premises are those of P1's `untyped.decode.sysLBH`; it is a second postcondition of that program.
No named premise.
-/
import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P3.UtDecodeA
import Fl4ProofsA64.P1.MdbLiveU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem ut_alignUp12A (y : BitVec 64) : (Fl4SpecA64.alignUp y 12).toNat % 4096 = 0 := by
  have h : Fl4SpecA64.alignUp y 12 &&& (4095#64) = 0#64 := by
    unfold Fl4SpecA64.alignUp
    have e : BitVec.ofNat 64 (2 ^ 12) - 1 = 4095#64 := by decide
    rw [e, BitVec.and_assoc, show ~~~(4095#64) &&& 4095#64 = 0#64 by decide, BitVec.and_zero]
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at this
  have e1 : (4095#64).toNat = 2 ^ 12 - 1 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- `utRetype_vcpu0A` from the creation-start record. -/
theorem utRetype_vcpu0_crtA {H1 : Heap} {Cs Sg OS1 : Set U64} (hA : P0.ArchTotal ar) {s1 : S}
    {slot p sb fi1 aligned nt us dest off win : U64}
    (C : CrtP st H1 Cs Sg OS1 s1 slot p sb fi1 false aligned nt us dest off win) (hn1 : nt.val = 1)
    (hal4 : aligned.val % 4096 = 0) (hb0 : 0 < aligned.val) (a : A) :
    untyped.retype st ar s1 a slot false aligned nt us dest off win false ⦃ r => r.1 = .Ok () ∧
      ∀ l, l < win.val → L.mem r.2.1 (wa (bjA aligned (zA nt.val us) l) 3664#u64) = 0#u64 ⦄ := by
  obtain ⟨hSA, -, hK⟩ := C.stz
  obtain ⟨hS, hR, hV, hUZ, -⟩ := hSA
  obtain ⟨-, -, hfi, hA0, hAw, hinj, hcan, -⟩ := C.ar
  have hz : 2 ^ (zA nt.val us).val = 4096 := by rw [hn1, zA_1 us]; norm_num
  rw [hz] at hAw
  have hnode := hK slot C.src p sb fi1 C.cap
  have hn0 := C.n0
  have hnA : Aligned (nwA st s1) := nodeAt_aligned hn0 (by rw [debug_val]; omega) (by rw [debug_val])
  have hnv : (nwA st s1).val = L.nodeBase s1 0#u64 + 88 := by
    rw [nodeAt_val hn0 (off := layout.node.DEBUG_TCBS) (by rw [debug_val]; omega), debug_val]
  have hnF : (nwA st s1).val < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (nwA st s1).val := by
    rcases hnode.1 _ C.core0 with g | g
    · left; omega
    · right; omega
  have hbase : L.nodeBase s1 0#u64 = (L.ksb s1).val + 223488 := by
    have := hn0.fits
    unfold LawfulStore.nodeBase
    simp
  have hks8 : (L.ksb s1).val % 8 = 0 := by have := hn0.align; omega
  have hksw : (L.ksb s1).val + 16 ≤ 2 ^ 64 := by have := hn0.fits; omega
  have hksF : (L.ksb s1).val + 8 < p.val + fi1.val ∨ p.val + 2 ^ sb.val ≤ (L.ksb s1).val + 8 := by
    rcases hnode.2 with g | g
    · left; omega
    · right; omega
  exact utRetype_vcpu0A hA C.heap C.os hS hR hV hUZ a C.src C.cap nt us dest off win aligned hn1 hal4 hb0 hfi hA0
    hAw hnA C.nc hnF C.hd hks8 hksw hksF C.dO C.dn C.dc hinj hcan C.hus

/-- A thread cap in a slot that was null at the creation's start is a new TCB. -/
theorem utCrt_threadA {H1 : Heap} {Sg OS1 : Set U64} {s1 s' : S} {slot p sb : U64} {dev : Bool}
    {aligned nt us dest off win : U64} (E : CrtE st H1 Sg OS1 s1 s' slot p sb dev aligned nt us dest off win)
    (hn : nt.val < 15) {y t : U64} (hy : y ∈ OS1) (h0 : capA st s1 y = .Null) (ht : capA st s' y = .Thread t) :
    nt.val = 1 ∧ ∃ j, j < win.val ∧ t = bjA aligned (zA nt.val us) j := by
  have ys : y ≠ slot := fun e => by
    obtain ⟨nfi, h⟩ := E.src
    rw [e, h] at ht; cases ht
  by_cases hd : ∃ j, j < win.val ∧ y = djA dest off j
  · obtain ⟨j, hj, rfl⟩ := hd
    rw [E.new j hj] at ht
    have key : ∀ n, n < 15 → ∀ b : U64, newCapA n b us dev = .Thread t → n = 1 ∧ t = b := by
      intro n hn' b h
      interval_cases n <;> simp [newCapA] at h <;> exact ⟨rfl, h.symm⟩
    obtain ⟨h1, e⟩ := key _ hn _ ht
    exact ⟨h1, j, hj, e⟩
  · rw [E.keep y hy ys (fun j hj e => hd ⟨j, hj, e⟩), h0] at ht
    cases ht

/-- **After the untyped decode, a thread cap in a formerly null slot names a TCB with no VCPU.** -/
theorem utDecode_vcpuA {H : Heap} {Cs Rp Nt OS : Set U64} (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ _ s' _ =>
      ∀ y ∈ OS, ((∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
          y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) →
        ∀ t, capA st s0 y = .Null → capA st s' y = .Thread t → L.mem s' (wa t 3664#u64) = 0#u64 ⦄ := by
  have R := UtDecP.of_live D B.sys P hcap B.ln B.vr B.ly
  have hslot : ∀ y, capA st s0 y = .Null → y ≠ slot := fun y h e => by
    rw [e, R.cap] at h; cases h
  refine untyped.decode.decG
    (P := fun _ s' => ∀ y ∈ OS, ((∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
        y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) →
      ∀ t, capA st s0 y = .Null → capA st s' y = .Thread t → L.mem s' (wa t 3664#u64) = 0#u64) hA a lbl
    len slot buf p sb fi dev (fun _ y _ _ t h0 ht => by rw [h0] at ht; cases ht) (fun h => (hfm.noShare h).elim)
    fun s2 reset aligned nt us dest off win e hU => ?_
  have hUA := hU
  obtain ⟨x, hxm, hx0, idx, dep, val, ers, hv64, erd, ees, hrs, eal, -⟩ := hUA
  obtain ⟨hn, hus, hval⟩ := untyped.retype_size.okA ers
  have hal4 : nt.val = 1 → aligned.val % 4096 = 0 := by
    intro h1
    have e12 : val.val = 12 := by rw [hval, h1]; exact zA_1 us
    rw [align_up_eqA _ val hv64] at eal
    have := congrArg UScalar.val (okinj eal)
    rw [← this, e12]
    exact ut_alignUp12A _
  have hb0 : dev = false → 0 < aligned.val := fun hd => by
    subst hd
    exact lt_of_lt_of_le (B.ly.ut0 slot R.src p sb fi R.cap) (CrtA.of_args R hU).pa
  -- the creation from a start record: both reset cases
  have create : ∀ (H1 : Heap) (OS1 : Set U64) (s1 : S) (a1 : A) (fi1 : U64) (d : Bool), d = dev →
      CrtP st H1 Cs H.frame OS1 s1 slot p sb fi1 d aligned nt us dest off win →
      untyped.retype st ar s1 a1 slot false aligned nt us dest off win d ⦃ r =>
        ∀ y ∈ OS1, ∀ t, capA st s1 y = .Null → capA st r.2.1 y = .Thread t →
          L.mem r.2.1 (wa t 3664#u64) = 0#u64 ⦄ := by
    intro H1 OS1 s1 a1 fi1 d hd C
    cases d
    · have hb := hb0 hd.symm
      by_cases h1 : nt.val = 1
      · refine WP.spec_mono (WP.spec_and (utRetype_vcpu0_crtA hA C h1 (hal4 h1) hb a1)
          (untyped.retype.liveRWH hA C hb a1)) ?_
        rintro r ⟨⟨-, hv⟩, E, -⟩ y hy t h0 ht
        obtain ⟨-, j, hj, rfl⟩ := utCrt_threadA E hn hy h0 ht
        exact hv j hj
      · refine WP.spec_mono (untyped.retype.liveRWH hA C hb a1) ?_
        rintro r ⟨E, -⟩ y hy t h0 ht
        exact absurd (utCrt_threadA E hn hy h0 ht).1 h1
    · refine WP.spec_mono (untyped.retype.liveD C a1) ?_
      rintro r ⟨E, -⟩ y hy t h0 ht
      exact absurd (utCrt_threadA E hn hy h0 ht).1 (C.ar.1 rfl).1
  obtain ⟨Ac', hb⟩ := R.blk
  obtain ⟨Q, Rq, q⟩ := hb.1
  obtain ⟨k, w⟩ := restart_frame (OS := OS) R.os q e
  cases reset
  · have C := CrtP.of0 R e hU
    refine WP.spec_mono (create H OS s2 a fi dev rfl C) ?_
    rintro r h y hy - t h0 ht
    exact h y hy t ((k.capA hy).trans h0) ht
  · have he := hrs.1 rfl
    cases dev
    · refine WP.spec_mono (untyped.retype.stZFCRUG hA R e a hU
        (fun _ _ s' => ∀ y ∈ OS, ((∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
            y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) →
          ∀ t, capA st s0 y = .Null → capA st s' y = .Thread t → L.mem s' (wa t 3664#u64) = 0#u64)
        (fun s1 i _ _ keep y hy hoff t h0 ht => by
          rw [keep y (hoff he) (hslot y h0), h0] at ht; cases ht)
        (fun s1 a1 _ keep C H' _ _ _ _ => WP.spec_mono (create _ _ s1 a1 _ false rfl C) fun r h y _ hoff t h0 ht =>
          h y (hoff he) t ((keep y (hoff he) (hslot y h0)).trans h0) ht)) ?_
      rintro ⟨r, s', a'⟩ ⟨H', OS', -, -, -, -, hK⟩
      exact hK
    · refine WP.spec_mono (untyped.retype.stZFCRdUG hA R e a hU
        (fun _ _ s' => ∀ y ∈ OS, ((∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
            y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) →
          ∀ t, capA st s0 y = .Null → capA st s' y = .Thread t → L.mem s' (wa t 3664#u64) = 0#u64)
        (fun s1 a1 _ keep C H' _ _ _ _ => WP.spec_mono (create _ _ s1 a1 _ true rfl C) fun r h y hy _ t h0 ht =>
          h y hy t ((keep y hy (hslot y h0)).trans h0) ht)) ?_
      rintro ⟨r, s', a'⟩ ⟨H', OS', -, -, -, -, hK⟩
      exact hK

/-- **Paired with `UtEnd`**: every new TCB of the decode has no VCPU. `hpost` is `utDecode_vcpuA`'s post. -/
theorem utEnd_vcpu0A {H H1 H' : Heap} {Cs OS OS1 : Set U64} {s0 s1 s' : S} {slot p sb : U64} {dev : Bool}
    {lo hi : Nat} {aligned nt us dest off win : U64}
    (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win) (h1 : nt.val = 1)
    (hoff : (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) → ∀ j, j < win.val →
      djA dest off j ∈ OffR p.val (p.val + 2 ^ sb.val) OS)
    (hpost : ∀ y ∈ OS, ((∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) →
        y ∈ OffR p.val (p.val + 2 ^ sb.val) OS) →
      ∀ t, capA st s0 y = .Null → capA st s' y = .Thread t → L.mem s' (wa t 3664#u64) = 0#u64) :
    ∀ j, j < win.val → L.mem s' (wa (bjA aligned (zA nt.val us) j) 3664#u64) = 0#u64 := by
  intro j hj
  refine hpost _ (U.os _ (U.dO j hj)) (fun he => hoff he j hj) _ (U.A.dn0 j hj) ?_
  rw [U.E.new j hj, h1]
  simp [newCapA]

end

end

end Fl4ProofsA64.P3
