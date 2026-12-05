/-
P1 (aarch64, A64-S1A gen 6): **the S1a boot column after `create_root_task` at a nonempty `Ub` / `Pt`** (Architect
ruling for gen 6, item 3: the items S1aBoot / S1aBootG kept at `Ub = ∅` / `Pt = ∅` generalised, the old forms kept
as corollaries).

After `create_root_task` the user words `Ub` (the root task's frames, `K.user`) and the page tables `Pt` (the root
task's VSpace) are nonempty. This module states each remaining `∅`-item at a general `Ub` / `Pt`:

* **(6') `VrOK` at `Ub`, `Pt`**: **`VrOK.bootU`** builds it from the table-only record at `Ub = Pt = ∅` (item 6 as
  A64-Boot states it, `boot_vrOK`) and facts about the new words: the `Pt` pages are 4 KiB `other` objects of a
  well-formed heap (`hPt`), off the `OS` slots (`hPO`) and off the globals (`hPK`); `Ub` is off the block (`KsU`)
  and off the `Pt` pages (`hPU`, from **`UbFr.offObj`** when no frame cap names a page table). At `Ub = Pt = ∅`
  the record is item 6 itself; **`VrOK.toEmpty`** is the converse projection.
* **`KsU` at `Ub`** stays the boot fact it is (S1aKsGlob's case fact, the root frames off the kernel-state block);
  **`KsU.ofFr`** derives it from the frame caps' objects being off the block (`UbFr`). **`UserKsOff.ofKsU`**: the
  same body.
* **`NtOffU H Ub`**: **`NtOffU.ofFr`**, derived (no boot fact) from `UbFr`, `FrameOK` and `HeapOK` (a frame is an
  `other` object, so it is not a notification and is disjoint from every one).
* **`KsBridge` at `Ub`**: S1aKsBr's `KsBridge.of_vrOK` already takes a general `Ub`; S1aBoot's `KsBridge.boot` is its
  `Ub = ∅` instance. No new lemma.
* **`BootPool.of_heapOK`**: the smart constructor of S1aBootG's `BootPool` from `HeapOK` (`os` / `vc` / `ub` from the
  disjointness of distinct heap objects, given each slot / VCPU / user word lies in an object other than the pool).
* **`BootItemsU`**: S1aBootG's `BootItemsG` at `Ub` / `Pt` (its `tab` at `Ub`, its `vr` at `Ub`, `Pt`) plus `ku`
  (`KsU`) and `uf` (`UbFr`). **`BootItemsG.toU`** (the gen-5 list at `Ub = Pt = ∅`) and **`BootItemsU.toG`** (the
  projection back); **`BootItemsU.column`** is `BootItemsG.column` at `toG` plus `KsBridge`, `UbPoolT`, `UserKsOff`
  and `NtOffU` at `Ub` (with `HeapOK H` and `FrameOK`).

S1aBoot's and S1aBootG's statements are unchanged.

Named premises: none. Case facts: none new (boot-state hypotheses only; `KsU` is S1aKsGlob's ruled fact).
-/
import Fl4ProofsA64.P1.S1aBootG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64}

/-! ## Heap disjointness at a 4 KiB `other` object -/

/-- A heap object other than a 4 KiB `other` object at `p` is disjoint from it. -/
theorem HeapOK.off12 (hH : HeapOK H) {p q : U64} {k : HKind} (hp : H p = some (.other 12)) (hq : H q = some k)
    (hne : q ≠ p) : q.val + 2 ^ k.bits ≤ p.val ∨ p.val + 4096 ≤ q.val := by
  have g := hH.disj q k p _ hq hp hne
  rwa [show (HKind.other 12).bits = 12 from rfl, show (2 : Nat) ^ 12 = 4096 by norm_num] at g

/-- A frame range (`12 ≤ bits`) is disjoint from a distinct 4 KiB `.other` object `p`. -/
theorem FrAt.off12 {ptr bits p : U64} (hH : HeapOK H) (h : FrAt H ptr bits) (h12 : 12 ≤ bits.val)
    (hp : H p = some (.other 12)) (e : ptr ≠ p) : ptr.val + 2 ^ bits.val ≤ p.val ∨ p.val + 4096 ≤ ptr.val := by
  obtain ⟨b, k, hb, -, h1, h2⟩ := h.obj
  by_cases hbp : b = p
  · subst hbp
    rw [hb] at hp
    have hk : k = 12 := HKind.other.inj (Option.some.inj hp)
    subst hk
    have h3 : 2 ^ 12 ≤ 2 ^ bits.val := Nat.pow_le_pow_right (by norm_num) h12
    have h4 : ptr.val ≠ b.val := fun h => e (UScalar.eq_of_val_eq h)
    norm_num at h3 h2
    omega
  · have g := HeapOK.off12 hH hp hb hbp
    simp only [HKind.bits] at g
    norm_num at g
    omega

/-- An aligned word of an `other` object is an `Ω` word and not an `Sg` word. -/
theorem HeapOK.otherW (hH : HeapOK H) {p b : U64} {z : Nat} (hp : H p = some (.other z)) (hal : Aligned b)
    (h1 : p.val ≤ b.val) (h2 : b.val < p.val + 2 ^ z) : b ∈ H.omega ∧ b ∉ H.frame := by
  refine ⟨⟨hal, p, _, hp, Or.inr (Or.inr (Or.inl ⟨z, rfl⟩)), h1, h2⟩, ?_⟩
  rintro ⟨-, q, k, hq, hk, q1, q2⟩
  by_cases e : q = p
  · subst e
    rw [hp] at hq
    obtain rfl := Option.some.inj hq
    rcases hk with h | ⟨_, h⟩ | ⟨h, -⟩ <;> cases h
  · have := hH.disj q k p _ hq hp e
    rw [show (HKind.other z).bits = z from rfl] at this
    omega

/-! ## The user words -/

section ub
variable {Ub : Set U64} {s : S}

/-- **Each `Ub` word lies in an `other` object** of the heap (`UbFr` over `FrameOK`). -/
theorem UbFr.inOther (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s) :
    ∀ b ∈ Ub, ∃ q z, H q = some (.other z) ∧ q.val ≤ b.val ∧ b.val < q.val + 2 ^ z := by
  intro b hb
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  obtain ⟨q, z, hq, hbz, hq1, hq2⟩ := (hF y hy ptr size rights x1 x2 x3 x4 hc bits hbits).obj
  exact ⟨q, z, hq, by omega, by omega⟩

/-- **`Ub` is off a 4 KiB `other` object no frame cap names** (a pool or a page table). -/
theorem UbFr.offObj (hH : HeapOK H) (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s) {p : U64}
    (hp : H p = some (.other 12))
    (hne : ∀ y ∈ OS, ∀ size rights x1 x2 x3 x4, capA st s y ≠ .Frame p size rights false x1 x2 x3 x4) :
    ∀ b ∈ Ub, ¬ (p.val ≤ b.val ∧ b.val < p.val + 4096) := by
  intro b hb ⟨g1, g2⟩
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  have hq := hF y hy ptr size rights x1 x2 x3 x4 hc bits hbits
  have e : ptr ≠ p := by rintro rfl; exact hne y hy size rights x1 x2 x3 x4 hc
  have h12 : 12 ≤ bits.val := by
    cases size <;> simp only [capability.FrameSize.bits] at hbits <;> rw [← okinj hbits] <;> simp
  have g := hq.off12 hH h12 hp e
  rcases g with g | g <;> omega

/-- **Boot (`Ub`): `NtOffU`**, derived: a frame is an `other` object, disjoint from every notification. -/
theorem NtOffU.ofFr (hH : HeapOK H) (hF : FrameOK st H OS s) (hU : UbFr st OS Ub s) : NtOffU H Ub := by
  intro b hb p hp ⟨g1, g2⟩
  obtain ⟨q, z, hq, h1, h2⟩ := UbFr.inOther hF hU b hb
  have e : p ≠ q := by rintro rfl; rw [hp] at hq; cases hq
  have := hH.disj p .ntfn q (.other z) hp hq e
  rw [show (HKind.other z).bits = z from rfl, show HKind.ntfn.bits = 6 from rfl,
    show (2 : Nat) ^ 6 = 64 by norm_num] at this
  omega

/-- **Boot (`Ub`): `KsU`** from the frame caps' objects being off the kernel-state block. -/
theorem KsU.ofFr {kb : U64} (hU : UbFr st OS Ub s)
    (hK : ∀ y ∈ OS, ∀ ptr size rights x1 x2 x3 x4, capA st s y = .Frame ptr size rights false x1 x2 x3 x4 →
      ∀ bits, size.bits = ok bits → ptr.val + 2 ^ bits.val ≤ kb.val ∨ kb.val + 788736 ≤ ptr.val) :
    KsU Ub kb := by
  intro b hb
  obtain ⟨y, hy, ptr, size, rights, x1, x2, x3, x4, bits, hc, hbits, h1, h2⟩ := hU b hb
  rcases hK y hy ptr size rights x1 x2 x3 x4 hc bits hbits with g | g <;> omega

/-- **Boot (`Ub`): `UserKsOff`** is `KsU` (the same body). -/
theorem UserKsOff.ofKsU {kb : U64} (h : KsU Ub kb) : UserKsOff Ub kb := h

end ub

/-! ## (6') `VrOK` at `Ub`, `Pt` -/

/-- A `Pt` word of 4 KiB `other` pages: aligned, inside its page (no wrap). -/
theorem PtW.obj {Pt : Set U64} (hH : HeapOK H) (hPt : ∀ p ∈ Pt, H p = some (.other 12)) {b : U64}
    (hb : PtW Pt b) : ∃ p ∈ Pt, Aligned b ∧ p.val ≤ b.val ∧ b.val < p.val + 4096 := by
  obtain ⟨p, hp, o, h1, h8, rfl⟩ := hb
  have hal := hH.align p _ (hPt p hp)
  have hf := hH.fits p _ (hPt p hp)
  simp only [HKind.bits] at hal hf
  rw [show (2 : Nat) ^ 12 = 4096 by norm_num] at hal hf
  have hv : (wa p o).val = p.val + o.val := wadd_val (by omega)
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · show (wa p o).val % 8 = 0
    rw [hv]; omega
  · rw [hv]; omega
  · rw [hv]; omega

theorem vsr_empty {kb : U64} {Pt : Set U64} {b : U64} (h : VsR kb ∅ b) : VsR kb Pt b := by
  rcases h with ⟨p, hp, -⟩ | h
  · exact absurd hp (Set.notMem_empty p)
  · exact Or.inr h

/-- **(6') ⇒ (6)**: the record at `Ub`, `Pt` projects to the table-only record. -/
theorem VrOK.toEmpty {Ω Sg Scs Vc Ub Pt : Set U64} {Z : U64 → Nat} {kb : U64}
    (h : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) : VrOK Ω Sg Scs Z OS Vc ∅ kb ∅ :=
  ⟨fun b hb => h.al b (vsr_empty hb), fun b hb => h.om b (vsr_empty hb), fun b hb => h.sg b (vsr_empty hb),
    fun b hb => h.sc b (vsr_empty hb), fun b hb => h.os b (vsr_empty hb), fun b hb => h.vc b (vsr_empty hb),
    fun b _ => Set.notMem_empty b, fun b hb => h.ks b (vsr_empty hb)⟩

/-- **(6) ⇒ (6')**: `VrOK` at the root task's `Ub` and `Pt` (module docstring; `Vc = ∅` at boot). -/
theorem VrOK.bootU {Ub Pt : Set U64} {kb : U64} (hH : HeapOK H)
    (h0 : VrOK H.omega H.frame H.scs H.scBits OS ∅ ∅ kb ∅) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hPt : ∀ p ∈ Pt, H p = some (.other 12))
    (hPO : ∀ p ∈ Pt, ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 4096 ≤ y.val)
    (hPK : ∀ p ∈ Pt, p.val + 4096 ≤ kb.val ∨ kb.val + 223488 ≤ p.val)
    (hKU : KsU Ub kb) (hPU : ∀ b ∈ Ub, ¬ PtW Pt b) :
    VrOK H.omega H.frame H.scs H.scBits OS ∅ Ub kb Pt := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb c hc => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb o ho => ?_⟩
  all_goals rcases hb with hb | hb
  all_goals first
    | (have h0' := Or.inr (a := PtW ∅ b) hb; first
        | exact h0.al b h0' | exact h0.om b h0' | exact h0.sg b h0' | exact h0.sc b h0' c hc
        | exact h0.os b h0' | exact h0.vc b h0' | exact h0.ks b h0' o ho)
    | skip
  · obtain ⟨_, _, hal, -⟩ := PtW.obj hH hPt hb
    exact hal
  · obtain ⟨p, hp, hal, h1, h2⟩ := PtW.obj hH hPt hb
    exact (HeapOK.otherW hH (hPt p hp) hal h1 (by rw [show (2 : Nat) ^ 12 = 4096 by norm_num]; exact h2)).1
  · obtain ⟨p, hp, hal, h1, h2⟩ := PtW.obj hH hPt hb
    exact (HeapOK.otherW hH (hPt p hp) hal h1 (by rw [show (2 : Nat) ^ 12 = 4096 by norm_num]; exact h2)).2
  · obtain ⟨p, hp, -, h1, h2⟩ := PtW.obj hH hPt hb
    obtain ⟨z, hz⟩ := hc
    rintro ⟨g1, g2⟩
    rw [Heap.scBits_eq hz] at g2
    have e : c ≠ p := by rintro rfl; rw [hPt c hp] at hz; cases hz
    have g := HeapOK.off12 hH (hPt p hp) hz e
    rw [show (HKind.sc z).bits = z from rfl] at g
    rcases g with g | g <;> omega
  · obtain ⟨p, hp, -, h1, h2⟩ := PtW.obj hH hPt hb
    rintro ⟨y, hy, g1, g2⟩
    rcases hPO p hp y hy with g | g <;> omega
  · rintro ⟨v, hv, -⟩
    exact Set.notMem_empty v hv
  · exact fun hu => hPU b hu hb
  · obtain ⟨o, h1, h2, -, rfl⟩ := hb
    intro hu
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    rcases hKU _ hu with g | g <;> omega
  · obtain ⟨p, hp, -, h1, h2⟩ := PtW.obj hH hPt hb
    intro e
    have hv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
    rw [e] at hv
    rcases hPK p hp with g | g <;> omega

/-! ## The pool smart constructor -/

/-- **`BootPool` from `HeapOK`**: the `os` / `vc` / `ub` fields from heap disjointness, given each slot, VCPU and user
word lies in an object other than the pool. -/
theorem BootPool.of_heapOK {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S} {p : U64} (hH : HeapOK H)
    (hp : H p = some (.other 12)) (hks : RegionOffNodes st Cs s p.val (p.val + 4096))
    (hos : ∀ y ∈ OS, ∃ q k, H q = some k ∧ q ≠ p ∧ q.val ≤ y.val ∧ y.val + 32 ≤ q.val + 2 ^ k.bits)
    (hvc : ∀ v ∈ Vc, H v = some (.other 12) ∧ v ≠ p)
    (hub : ∀ b ∈ Ub, ∃ q k, H q = some k ∧ q ≠ p ∧ InObj q k b)
    (hn : ∃ y ∈ OS, ∃ b, capA st s y = .AsidPool p b)
    (hr : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
      (L.mem s (wa p o) &&& 3#u64) = vspace.ROOT_S1 ∧ H (L.mem s (wa p o)) = some (.other 12) ∧
        L.mem s (wa p o) ∈ Tb ∧ Lv (L.mem s (wa p o)) = 0) :
    BootPool st H Cs OS Vc Ub Tb Lv s p := by
  refine ⟨hp, hks, fun y hy => ?_, fun v hv => ?_, fun b hb => ?_, hn, hr⟩
  · obtain ⟨q, k, hq, hne, h1, h2⟩ := hos y hy
    rcases HeapOK.off12 hH hp hq hne with g | g <;> omega
  · obtain ⟨h12, hne⟩ := hvc v hv
    have g := HeapOK.off12 hH hp h12 hne
    rwa [show (HKind.other 12).bits = 12 from rfl, show (2 : Nat) ^ 12 = 4096 by norm_num] at g
  · obtain ⟨q, k, hq, hne, h1, h2⟩ := hub b hb
    rintro ⟨g1, g2⟩
    rcases HeapOK.off12 hH hp hq hne with g | g <;> omega

/-! ## The boot list at `Ub` / `Pt` -/

/-- A boot table at `Ub` is one at any smaller `Ub'`. -/
theorem BootTab.monoU {Vc Ub Ub' Tb : Set U64} {Lv : U64 → Nat} {s : S} (h : BootTab st H Cs OS Vc Ub Tb Lv s)
    (hs : Ub' ⊆ Ub) : BootTab st H Cs OS Vc Ub' Tb Lv s := fun b hb hne =>
  let P := h b hb hne
  ⟨P.obj, P.ks, P.os, P.vc, fun x hx => P.ub x (hs hx), P.named, P.root⟩

variable (st) in
/-- **`BootItemsG` at the root task's `Ub` / `Pt`** (module docstring): `tab` at `Ub`, `vr` at `Ub`, `Pt`, plus
`ku` and `uf`. -/
structure BootItemsU (H : Heap) (Cs OS Ub Tb Pt : Set U64) (Lv : U64 → Nat) (P : capability.Cap → Prop) (s : S) :
    Prop where
  tab : BootTab st H Cs OS ∅ Ub Tb Lv s
  dsc : ∀ p ∈ Tb, Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Tb ∧
      Lv (wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = Lv p + 1
  sp : SlotPlaced H OS
  ts : TcbSlotsOS H.tcbs OS
  hk : HeapKsOff H (L.ksb s)
  sk : SlotKs OS (L.ksb s)
  vr : VrOK H.omega H.frame H.scs H.scBits OS ∅ Ub (L.ksb s) Pt
  sb : ∀ t ∈ H.tcbs, sbWordA t ∈ OS
  vw : ∀ t ∈ H.tcbs, L.mem s (wa t 3664#u64) = 0#u64 ∧ L.mem s (runVcpuA t) = 0#u64
  caps : BootCaps st P OS s
  ku : KsU Ub (L.ksb s)
  uf : UbFr st OS Ub s

section items
variable {Tb : Set U64} {Lv : U64 → Nat} {P : capability.Cap → Prop} {s : S}

/-- **The gen-5 list is the `Ub = Pt = ∅` instance.** -/
theorem BootItemsG.toU (B : BootItemsG st H Cs OS Tb Lv P s) : BootItemsU st H Cs OS ∅ Tb ∅ Lv P s :=
  ⟨B.tab, B.dsc, B.sp, B.ts, B.hk, B.sk, B.vr, B.sb, B.vw, B.caps, KsU.empty _, fun _ h => h.elim⟩

/-- **The projection back to the gen-5 list.** -/
theorem BootItemsU.toG {Ub Pt : Set U64} (B : BootItemsU st H Cs OS Ub Tb Pt Lv P s) : BootItemsG st H Cs OS Tb Lv P s :=
  ⟨B.tab.monoU (Set.empty_subset _), B.dsc, B.sp, B.ts, B.hk, B.sk, B.vr.toEmpty, B.sb, B.vw, B.caps⟩

/-- **The boot column at `Ub` / `Pt`**: `BootItemsG.column` plus the `Ub` items (with `HeapOK H` and `FrameOK`). -/
theorem BootItemsU.column {Ub Pt : Set U64} (B : BootItemsU st H Cs OS Ub Tb Pt Lv P s) (hH : HeapOK H)
    (hF : FrameOK st H OS s) (Pp : Set U64) :
    (S1aCase st H Cs OS s ∧ PlaceNU H OS (PoolSet st Pp s) s ∧ PoolNamed st OS s ∧ PoolIdx st OS s ∧
      VsTy st (L.ksb s) (PoolSet st Set.univ s) Tb Lv s ∧ VcOK H.tcbs H.scs H.scBits OS ∅ ∅ ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits ∅ ∅ s ∧ KsBridge st H OS ∅ s ∧ VcCap st ∅ OS s ∧
      CapInv st P OS s ∧ UserOffFr st OS s ∧ UbPoolT st ∅ s) ∧
    KsBridge st H OS Ub s ∧ UbPoolT st Ub s ∧ UserKsOff Ub (L.ksb s) ∧ NtOffU H Ub :=
  ⟨B.toG.column hH Pp, KsBridge.of_vrOK B.hk B.sk B.ku B.vr, UbPoolT.bootG B.tab, UserKsOff.ofKsU B.ku,
    NtOffU.ofFr hH hF B.uf⟩

end items

end ST
end R
end W7

end

end Fl4ProofsA64.P1
