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

* (gen 132, item 3) the ruled S1a case facts **`HeapKsOff`** (`PlaceA.ks`), **`SlotPlaced`** (`PlaceA.slot`),
  **`PoolObj`** (`PlaceA.pool`: `pool_of_poolObj`, `pool_of_poolObjO`), **`UserKsOff`** (`PlaceA.userKs`),
  **`NtOffU`** (`PlaceA.userNt`, the sibling of `UserOK`), `placeA_cases`; each docstring says why it is not
  derivable at one state. Their preservation: S1aKeep and the gen-132 handoff.

Named premises: none. Case facts: none new before gen 132 (`PoolOff`, `TcbSlotsOS` as at the entry); gen 132 (ruled):
`HeapKsOff`, `SlotPlaced`, `PoolObj`, `UserKsOff`, `NtOffU`.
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

/-! ## (gen 132) The S1a case facts (Architect ruling of gen 132, item 3) and their `PlaceA` fields -/

/-- **[case fact, ruled gen 132 (S1a fact 1); body restated gen 136 to the x86 `JKern.hks` / `JKern.hksIn` shape]
`HeapKsOff`** (`PlaceA.ks` / `PlaceA.ksIn`; `ks::SIZE` = 788736): (1) every non-`other` heap object is off the
kernel-state block `[kb, kb + 788736)`; (2) (tightened by the Architect's ruling of 02:53Z) every `other` object is off
it, or inside the static globals `[kb, kb + 223488)`, or inside the ASID table `[kb + 772352, kb + 773376)`; the 128
per-core nodes `[kb + 223488, kb + 772352)` stay object-free. The globals and the table are `other`-object words of `H`
(so `BXI … H.omega …` / `VrOK H.omega …` hold together with this, S1aKsGlob's `heapKsOff_witness`).
Dynamically allocated `other` sets (`Ub`, `Vc`, pools) are placed off the block by explicit facts, not by this one.
Not derivable at one state: MdbVUS / QueueRetype's `KsOffA` places only the RAM untypeds' regions, and `HeapOK` does
not place the objects in untypeds. Kept by deletion and IPC (same `H`); by MakePool (S1aKeep's `HeapKsOff.poolH`); by
retype (S1aRetype's `UtEnd.heapKsOff`: the new objects lie in a `KsOffA` region). -/
def HeapKsOff (H : Heap) (kb : U64) : Prop :=
  (∀ p k, H p = some k → (∀ z, k ≠ .other z) → p.val + 2 ^ k.bits ≤ kb.val ∨ kb.val + 788736 ≤ p.val) ∧
  (∀ p z, H p = some (.other z) → p.val + 2 ^ z ≤ kb.val ∨ kb.val + 788736 ≤ p.val ∨
    (kb.val ≤ p.val ∧ p.val + 2 ^ z ≤ kb.val + 223488) ∨
    (kb.val + 772352 ≤ p.val ∧ p.val + 2 ^ z ≤ kb.val + 773376))

/-- **[case fact, ruled gen 132 (S1a fact 2)] `SlotPlaced`**: every `OS` slot is 32-aligned inside one heap object,
a TCB (below offset 224) or an `other` object (`PlaceA.slot`). Not derivable: `OSOK` has 8-alignment and per-word
classes only (the four words of a slot may lie in different `Ω` objects, of any `Ω` kind). -/
def SlotPlaced (H : Heap) (OS : Set U64) : Prop :=
  ∀ x ∈ OS, x.val % 32 = 0 ∧ ∃ q k, H q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + 2 ^ k.bits ∧
    (k = .tcb → x.val + 32 ≤ q.val + 224) ∧ (k = .tcb ∨ ∃ z, k = .other z)

/-- **[case fact, ruled gen 132 (S1a fact 3)] `PoolObj`**: every nonzero ASID-table entry's pool is a 4 KiB `other`
object of the heap (`PlaceA.pool`). Not derivable from `PoolNamed` + `SysL`: `SysL` types no `AsidPool` cap (its
cap predicates are `FrP`, `UtCP`, `CnOP`, `ScCapP`, `IdP`, `CtOffP`, `FrOffP`, `EptSlot`), and `LiveNamed` runs
object → cap. -/
def PoolObj (st : machine.Store S) [L : LawfulStore st] (H : Heap) (s : S) : Prop :=
  ∀ i, vspace.asid_table st s i ⦃ pool => pool ≠ 0#u64 → H pool = some (.other 12) ⦄

/-- **[case fact, ruled gen 132 (S1a fact 4)] `UserKsOff`**: the user words are off the kernel-state block
(`PlaceA.userKs`). Not derivable from `SysL.fo`: `FrOff`'s `RegOffK` places a frame object off `[kb, kb + 223488)`
and off the nodes of `Cs` only (not the unused nodes, the ASID table or the block's tail), and `UserOK` relates `U`
to no frame cap. It reads only `U` and the block base, which every arm keeps: kept everywhere. -/
def UserKsOff (U : Set U64) (kb : U64) : Prop := ∀ b ∈ U, b.val < kb.val ∨ kb.val + 788736 ≤ b.val

/-- **[case fact, ruled gen 132 (S1a fact 5)] `NtOffU`**: the user words are off the notifications' 64 bytes
(`PlaceA.userNt`; layout.rs:43, the notification object is 64 bytes). The sibling of `UserOK` (its 16-byte `eps`
clause kept): widening `UserOK` in place would change its body and at least 7 statements spelling the 16-byte clause
(QueueIpc's `UserOK`, MdbLiveT ×2, QueueSignal ×2, QueueFinal, QueueHeapFree) plus the proofs constructing
`UserOK` (QueueScBindVm ×2, QueueSchedCtl), over the ~10 the ruling allows. Not derivable: `Heap.omega`'s
notification words are `BADGE`, `BOUND_TCB`, `SC` (offsets 16–39) only. -/
def NtOffU (H : Heap) (U : Set U64) : Prop :=
  ∀ b ∈ U, ∀ p, H p = some .ntfn → ¬ (p.val ≤ b.val ∧ b.val < p.val + 64)

/-- **`PlaceA.pool`**: a nonzero ASID-table entry's pool is a heap `other 12` object. -/
theorem pool_of_poolObj {s : S} (h : PoolObj st H s) {i : U64} (hne : L.mem s (wa (L.ksb s) (AtOff i)) ≠ 0#u64) :
    H (L.mem s (wa (L.ksb s) (AtOff i))) = some (.other 12) := by
  have h0 := h i
  rw [vspace.asid_table.eq] at h0
  exact (WP.spec_ok _).1 h0 hne

/-- **`PlaceA.pool` over the nonzero entries** (`vsTy_entries`'s pool set: an offset `o` of the table range). -/
theorem pool_of_poolObjO {s : S} (h : PoolObj st H s) {o : U64} (h1 : 772352 ≤ o.val) (h2 : o.val < 773376)
    (h8 : o.val % 8 = 0) (hne : L.mem s (wa (L.ksb s) o) ≠ 0#u64) : H (L.mem s (wa (L.ksb s) o)) = some (.other 12) := by
  let i : U64 := ⟨BitVec.ofNat 64 ((o.val - 772352) / 8)⟩
  have hi : i.val = (o.val - 772352) / 8 := by
    show (BitVec.ofNat 64 _).toNat = _
    simp only [BitVec.toNat_ofNat]; omega
  have e : AtOff i = o := by
    apply UScalar.eq_of_val_eq
    unfold AtOff
    have ha : (i &&& 127#u64).val = i.val := by
      rw [UScalar.val_and]
      have e : (127#u64).val = 2 ^ 7 - 1 := by simp
      rw [e, Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq]
    rw [ha]
    simp [U64.size_def, U64.numBits] <;> omega
  rw [← e] at hne ⊢
  exact pool_of_poolObj h hne

/-- **`PlaceA.ks`**, **`PlaceA.slot`**, **`PlaceA.userKs`**, **`PlaceA.userNt`**: the case facts as stated. -/
theorem placeA_cases {s : S} (h1 : HeapKsOff H (L.ksb s)) (h2 : SlotPlaced H OS) (h4 : UserKsOff U (L.ksb s))
    (h5 : NtOffU H U) :
    ((∀ p k, H p = some k → (∀ z, k ≠ .other z) → p.val + 2 ^ k.bits ≤ (L.ksb s).val ∨
        (L.ksb s).val + 788736 ≤ p.val) ∧
      (∀ p z, H p = some (.other z) → p.val + 2 ^ z ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ p.val ∨
        ((L.ksb s).val ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 223488) ∨
        ((L.ksb s).val + 772352 ≤ p.val ∧ p.val + 2 ^ z ≤ (L.ksb s).val + 773376))) ∧
    (∀ x ∈ OS, x.val % 32 = 0 ∧ ∃ q k, H q = some k ∧ q.val ≤ x.val ∧ x.val + 32 ≤ q.val + 2 ^ k.bits ∧
      (k = .tcb → x.val + 32 ≤ q.val + 224) ∧ (k = .tcb ∨ ∃ z, k = .other z)) ∧
    (∀ b ∈ U, b.val < (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ b.val) ∧
    (∀ b ∈ U, ∀ p, H p = some .ntfn → ¬ (p.val ≤ b.val ∧ b.val < p.val + 64)) :=
  ⟨h1, h2, h4, h5⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
