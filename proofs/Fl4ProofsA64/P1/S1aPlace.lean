/-
P1 (aarch64, gen 131): **S1a, the single-state placement facts** (Architect ruling of gen 131, item C (ii)).

The A64-P3 line's S1b bridges (branch `par/a64-s1b`, `P2/S1bLay.lean`) consume an entry interface `EntryInvA` and a
placement record `PlaceA` [J]. The fields that follow from A64 P1's facts at one state are proved here, stated in P1
terms (P1 does not import P2; each lemma names the field it discharges). The map of every field (single state, or
arm-level preservation and which arms) is in the a64 handoff, §135.

* **`ksw_of_sysL`** (`EntryInvA.ksw`): MdbLive's `A64Layout.ksw` (widened to `ks::SIZE` in gen 129).
* **`tslot_of_tcbSlots`** (`PlaceA.tslot`, seven slots): MdbDomQ's `TcbSlotsOS` (the entry case fact `hTS`).
* **`PoolOff.word`**: an aligned word of a nonzero ASID-table entry's 4 KiB is one of MdbAsidA's `PoolW` words.
* **`poolNS_of_poolOff`** (`PlaceA.poolNS`, with `Pp` the nonzero table entries): no `OS` slot starts in a pool
  (`PoolW.os`).
* **`poolU_of_poolOff`** (`PlaceA.poolU`): no user word lies in a pool (`PoolW.om` against `UserOK`'s `b ∉ Ω`).
* **`vcU_of_vcTy`** (`PlaceA.VcU`, the P2-A64 cut line's proposed [J] `VcU`): no user word is a VCPU word
  (QueueUnbindB's `VcObj` words are `Ω` words, `UserOK`'s are not).
* **`vsTy_entries`**: `VsTy` over any pool set restricts to the set of nonzero table entries (the `Pp` the two pool
  facts above are stated for).

Named premises: none. Case facts: none new (`PoolOff`, `TcbSlotsOS` as at the entry).
-/
import Fl4ProofsA64.P1.MdbPoolN
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T Ω Sg : Set U64} {H : Heap}
variable {Cs U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

/-- **`EntryInvA.ksw`**: the state block does not wrap. -/
theorem ksw_of_sysL {s : S} (B : SysL st H Cs OS ia ie s) : (L.ksb s).val + 788736 ≤ 2 ^ 64 := B.ly.ksw

/-- **`PlaceA.tslot`**: a TCB's seven slots are slots of `OS`. -/
theorem tslot_of_tcbSlots (h : TcbSlotsOS H.tcbs OS) :
    ∀ t, H t = some .tcb → ∀ i : U64, i.val < 7 → slotIdx t i ∈ OS := fun t ht i hi => h t ht i hi

/-- **An aligned word of a nonzero ASID-table entry's 4 KiB is a `PoolW` word** (`asid` its index in the pool). -/
theorem PoolOff.word {s : S} (hPO : PoolOff st H Cs OS s) {i : U64}
    (hne : L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64) {x : U64} (hx : Aligned x)
    (h1 : (L.mem s (wa (L.ksb s) (AtOff i))).val ≤ x.val)
    (h2 : x.val < (L.mem s (wa (L.ksb s) (AtOff i))).val + 4096) : PoolW st H Cs OS s x := by
  generalize hpl : L.mem s (wa (L.ksb s) (AtOff i)) = pl at hne h1 h2
  have h0 := hPO i
  rw [vspace.asid_table.eq, hpl] at h0
  have hw := (WP.spec_ok _).1 h0 hne
  have hxb : x.val < 2 ^ 64 := by have := x.hBounds; simpa [U64.size_def, U64.numBits] using this
  have e0 : (core.num.U64.wrapping_mul (0#u64 &&& 511#u64) 8#u64).val = 0 := by
    rw [mul8_val (and511 _), UScalar.val_and]; simp
  have hal0 : pl.val % 8 = 0 := by
    have h := (hw 0#u64).al
    unfold Aligned at h
    rwa [wadd_val (by rw [e0]; omega), e0, Nat.add_zero] at h
  let k : U64 := ⟨BitVec.ofNat 64 ((x.val - pl.val) / 8)⟩
  have hk : k.val = (x.val - pl.val) / 8 := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have hka : (k &&& 511#u64).val = k.val := by
    rw [UScalar.val_and]
    have e : (511#u64).val = 2 ^ 9 - 1 := by simp
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hm : (core.num.U64.wrapping_mul (k &&& 511#u64) 8#u64).val = x.val - pl.val := by
    rw [mul8_val (and511 _), hka, hk]; unfold Aligned at hx; omega
  have e : wa pl (core.num.U64.wrapping_mul (k &&& 511#u64) 8#u64) = x :=
    UScalar.eq_of_val_eq (by rw [wadd_val (by rw [hm]; omega), hm]; omega)
  rw [← e]
  exact hw k

/-- **`PlaceA.poolNS`**: no slot of `OS` starts inside a nonzero ASID-table entry's pool. -/
theorem poolNS_of_poolOff (hO : OSOK T Ω Sg OS) {s : S} (hPO : PoolOff st H Cs OS s) {i : U64}
    (hne : L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64) :
    ∀ x ∈ OS, ¬ ((L.mem s (wa (L.ksb s) (AtOff i))).val ≤ x.val ∧
      x.val < (L.mem s (wa (L.ksb s) (AtOff i))).val + 4096) :=
  fun x hx ⟨h1, h2⟩ => (PoolOff.word hPO hne (hO.al0 hx) h1 h2).os x hx ⟨le_refl _, by omega⟩

/-- **`PlaceA.poolU`**: no user word lies in a nonzero ASID-table entry's pool. -/
theorem poolU_of_poolOff {s : S} (hU : UserOK st T Cs H.omega H U s) (hPO : PoolOff st H Cs OS s) {i : U64}
    (hne : L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64) :
    ∀ b ∈ U, ¬ ((L.mem s (wa (L.ksb s) (AtOff i))).val ≤ b.val ∧
      b.val < (L.mem s (wa (L.ksb s) (AtOff i))).val + 4096) :=
  fun b hb ⟨h1, h2⟩ => (hU b hb).2.1 (PoolOff.word hPO hne (hU b hb).1.1 h1 h2).om

/-- **`PlaceA.VcU`**: no user word is a VCPU word. -/
theorem vcU_of_vcTy {Rp Scs : Set U64} {Z : U64 → Nat} {Vc Ub : Set U64} {s : S}
    (hU : UserOK st T Cs Ω H U s) (hV : VcTy st T Cs Ω H Sg Scs Z Vc Ub s) : ∀ b ∈ U, ¬ VcW Vc b :=
  fun b hb ⟨v, hv, o, ho, h8, e⟩ => (hU b hb).2.1 (by rw [e]; exact ((hV.obj v hv).1 o ho h8).2.1)

/-- **`VsTy` restricted to the nonzero table entries** (the `Pp` of `poolNS_of_poolOff` / `poolU_of_poolOff`). -/
theorem vsTy_entries {kb : U64} {Pp Tb : Set U64} {Lv : U64 → Nat} {s : S} (h : VsTy st kb Pp Tb Lv s) :
    VsTy st kb {p | p ∈ Pp ∧ ∃ o : U64, 772352 ≤ o.val ∧ o.val < 773376 ∧ o.val % 8 = 0 ∧
      L.mem s (wa kb o) = p ∧ p ≠ 0#u64} Tb Lv s :=
  ⟨fun o h1 h2 h8 hne => ⟨h.tbl o h1 h2 h8 hne, o, h1, h2, h8, rfl, hne⟩, fun p hp => h.pool p hp.1, h.desc⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
