/-
P1 (aarch64, A64-S1A gen 5): **the S1a boot column at the state after `create_root_task`** (Architect ruling 05:13Z,
item 4: S1aBoot's boot items (1) and (9) generalised, both strict weakenings).

S1aBoot (gen 3) takes item (1), a zeroed ASID table, and item (9), null `OS` slots. Both are false after
`create_root_task`: `init_asid_pool` writes the `IT_ASID` table entry (boot.rs:668–673), and the root CNode and root
TCB slots hold caps. This module replaces them with:

* **(1') `BootTab`**: every nonzero ASID-table entry `p` is a **`BootPool`**:
  * `obj`: a 4 KiB `other` object of `H`;
  * `ks`: off the CNode nodes and the kernel-state block (`RegionOffNodes`);
  * `os`, `vc`, `ub`: off every `OS` slot, off `Vc`'s VCPUs (`K.vcpus`) and off the user words (`K.user`);
  * `named`: named by an `OS` cap `AsidPool p _` (the root task's pool cap);
  * `root`: every nonzero slot is a `ROOT_S1` entry (tag 0) naming a 4 KiB `other` object of `H` that is a level-0
    table of the ghost set `Tb`. This matches `init_asid_pool` at `IT_ASID`.
* **(9') `BootCaps P`**: the slots hold boot caps satisfying `CapInv P`, `UserOffFr`, no VCPU cap (`nvc`), and the
  pool-index link `idx` (an `AsidPool p base` cap's pool is the table entry at `base >>> 9`). `TcbSlotsOS` (item 3)
  and the zero `VCPU` / `RUN_VCPU` bindings (item 8) stay the items they already are.
* **The old items as corollaries:** **`BootTab.ofZero`** (zero table) and **`BootCaps.ofNull`** (null slots, given
  `P .Null`).
* **The column at (1') / (9')**: `PoolObj.bootG`, `PoolNamed.bootG`, `PoolOff.bootG` (and `BootPool.poolW`, with
  `HeapOK H`), `VsTy.bootG` (at `Pp = PoolSet st univ s`, with `Tb`'s closure `dsc`), `S1aCase.bootG`,
  `placeNU_bootG`, `UbPoolT.bootG`, `PoolIdx.bootG`, `VcCap.bootG`.
* **`BootItemsG`**: A64-Boot's nine items with (1) and (9) replaced, plus `dsc`. **`BootItemsG.column`** derives the
  column from it. A `BootItems` record `B` gives `BootItemsG` as
  `{ B with tab := BootTab.ofZero B.zt, caps := BootCaps.ofNull hP0 B.nl, dsc := (Tb = ∅) }`.

S1aBoot's statements are unchanged, so `BootItems.column` builds as before.

Named premises: none. Case facts: none new (boot-state hypotheses only).
-/
import Fl4ProofsA64.P1.S1aBoot
import Fl4ProofsA64.P1.S1aUbRt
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

/-! ## (1') The table -/

variable (st) in
/-- **A boot ASID pool** at `p` (module docstring, item (1')). -/
structure BootPool (H : Heap) (Cs OS Vc Ub Tb : Set U64) (Lv : U64 → Nat) (s : S) (p : U64) : Prop where
  obj : H p = some (.other 12)
  ks : RegionOffNodes st Cs s p.val (p.val + 4096)
  os : ∀ y ∈ OS, y.val + 32 ≤ p.val ∨ p.val + 4096 ≤ y.val
  vc : ∀ v ∈ Vc, v.val + 4096 ≤ p.val ∨ p.val + 4096 ≤ v.val
  ub : ∀ b ∈ Ub, ¬ (p.val ≤ b.val ∧ b.val < p.val + 4096)
  named : ∃ y ∈ OS, ∃ b, capA st s y = .AsidPool p b
  root : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s (wa p o) ≠ 0#u64 →
    (L.mem s (wa p o) &&& 3#u64) = vspace.ROOT_S1 ∧ H (L.mem s (wa p o)) = some (.other 12) ∧
      L.mem s (wa p o) ∈ Tb ∧ Lv (L.mem s (wa p o)) = 0

variable (st) in
/-- **(1') Every nonzero ASID-table entry is a boot pool.** -/
def BootTab (H : Heap) (Cs OS Vc Ub Tb : Set U64) (Lv : U64 → Nat) (s : S) : Prop :=
  ∀ b, AsW (L.ksb s) b → L.mem s b ≠ 0#u64 → BootPool st H Cs OS Vc Ub Tb Lv s (L.mem s b)

section tab
variable {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S}

/-- **(1) ⇒ (1')**: a zeroed table. -/
theorem BootTab.ofZero (hZ : ∀ b, AsW (L.ksb s) b → L.mem s b = 0#u64) : BootTab st H Cs OS Vc Ub Tb Lv s :=
  fun b hb hne => absurd (hZ b hb) hne

variable (hT : BootTab st H Cs OS Vc Ub Tb Lv s)
include hT

/-- **Boot (1'): `PoolObj`.** -/
theorem PoolObj.bootG : PoolObj st H s := fun i => by
  rw [vspace.asid_table.eq]; exact (WP.spec_ok _).2 fun h => (hT _ (asW_at _ i) h).obj

/-- **Boot (1'): `PoolNamed`.** -/
theorem PoolNamed.bootG : PoolNamed st OS s := fun i => by
  rw [vspace.asid_table.eq]; exact (WP.spec_ok _).2 fun h => (hT _ (asW_at _ i) h).named

/-- **Boot (1'): S1b's `UbA.pool` over the table** (`UbPoolT`). -/
theorem UbPoolT.bootG : UbPoolT st Ub s := fun i h b hb => (hT _ (asW_at _ i) h).ub b hb

/-- **Boot (1'): the pool set is made of boot pools.** -/
theorem PoolSet.bootG (Pp : Set U64) : ∀ p ∈ PoolSet st Pp s, BootPool st H Cs OS Vc Ub Tb Lv s p := by
  rintro p ⟨-, o, h1, h2, h8, rfl, hne⟩
  exact hT _ ⟨o, h1, h2, h8, rfl⟩ hne

/-- **Boot (1'): `VsTy`** over the table's pools and `Tb`, given `Tb`'s closure (`VsTy.desc`). -/
theorem VsTy.bootG
    (hD : ∀ p ∈ Tb, Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
      wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Tb ∧
        Lv (wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = Lv p + 1) :
    VsTy st (L.ksb s) (PoolSet st Set.univ s) Tb Lv s := by
  refine ⟨fun o h1 h2 h8 hne => ⟨Set.mem_univ _, o, h1, h2, h8, rfl, hne⟩, ?_, hD⟩
  intro p hp o g1 g8 hne
  obtain ⟨g0, -, gT, gL⟩ := PoolSet.bootG hT Set.univ p hp |>.root o g1 g8 hne
  refine ⟨fun _ => ⟨gT, gL⟩, fun h2 => ?_⟩
  rw [g0, rs1] at h2
  exact absurd h2 (by decide)

end tab

/-- **A boot pool's entry words are `PoolW` words** (MdbPoolN's `PoolW.newPool` argument over `H`). -/
theorem BootPool.poolW {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S} {p : U64} (hH : HeapOK H)
    (P : BootPool st H Cs OS Vc Ub Tb Lv s p) (asid : U64) :
    PoolW st H Cs OS s (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
  have hp := hH.align p _ P.obj
  have hf := hH.fits p _ P.obj
  simp only [HKind.bits] at hp hf
  have h4 : (2 : Nat) ^ 12 = 4096 := by norm_num
  rw [h4] at hp hf
  have ha := and511 asid
  have hm := mul8_val (and511 asid)
  have hv : (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)).val = p.val + (asid &&& 511#u64).val * 8 :=
    by rw [wadd_val (by rw [hm]; omega), hm]
  have hal : Aligned (wa p (core.num.U64.wrapping_mul (asid &&& 511#u64) 8#u64)) := by
    show _ % 8 = 0; rw [hv]; omega
  refine ⟨hal, ⟨hal, p, _, P.obj, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), ?_⟩, ?_, fun y hy hyb => ?_,
    RegionOffNodes.sub P.ks (by rw [hv]; omega) (by rw [hv]; omega) (by omega)⟩
  · unfold InObj; simp only [HKind.bits, h4]; rw [hv]; omega
  · rintro ⟨-, q, k, hq, hk, hin⟩
    have hne : q ≠ p := by
      rintro rfl
      rw [P.obj] at hq
      cases hq
      rcases hk with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
    obtain ⟨i1, i2⟩ := hin
    have g := hH.disj q k p _ hq P.obj hne
    rw [show (HKind.other 12).bits = 12 from rfl, h4] at g
    omega
  · rw [hv] at hyb
    rcases P.os y hy with g | g <;> omega

/-- **Boot (1'): `PoolOff`** (with `HeapOK H`). -/
theorem PoolOff.bootG {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S} (hH : HeapOK H)
    (hT : BootTab st H Cs OS Vc Ub Tb Lv s) : PoolOff st H Cs OS s := fun i => by
  rw [vspace.asid_table.eq]; exact (WP.spec_ok _).2 fun h asid => (hT _ (asW_at _ i) h).poolW hH asid

/-- **Boot (1'): `S1aCase`.** -/
theorem S1aCase.bootG {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S} (hH : HeapOK H) (hS : SlotPlaced H OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hT : BootTab st H Cs OS Vc Ub Tb Lv s) : S1aCase st H Cs OS s :=
  ⟨hS, hTS, PoolOff.bootG hH hT, PoolObj.bootG hT⟩

/-- **Boot (1'): `PlaceNU`** over the pool set. -/
theorem placeNU_bootG {Vc Ub Tb : Set U64} {Lv : U64 → Nat} {s : S} (hH : HeapOK H) (hS : SlotPlaced H OS)
    (hTS : TcbSlotsOS H.tcbs OS) (hT : BootTab st H Cs OS Vc Ub Tb Lv s) (Pp : Set U64) :
    PlaceNU H OS (PoolSet st Pp s) s :=
  placeNU_of (S1aCase.bootG hH hS hTS hT) Pp

/-! ## (9') The slots -/

variable (st) in
/-- **(9') The boot caps** (module docstring). -/
structure BootCaps (P : capability.Cap → Prop) (OS : Set U64) (s : S) : Prop where
  ci : CapInv st P OS s
  nvc : ∀ y ∈ OS, ∀ v, capA st s y ≠ .Vcpu v
  uf : UserOffFr st OS s
  idx : ∀ y ∈ OS, ∀ p base, capA st s y = .AsidPool p base → base.val >>> 9 < 128 ∧
    ∀ i : U64, i.val < 128 → L.mem s (wa (L.ksb s) (AtOff i)) = p → p ≠ 0#u64 → i.val = base.val >>> 9

section caps
variable {P : capability.Cap → Prop} {s : S}

/-- **(9) ⇒ (9')**: null slots. -/
theorem BootCaps.ofNull (hP0 : P .Null) (h : ∀ x ∈ OS, capA st s x = .Null) : BootCaps st P OS s := by
  refine ⟨CapInv.empty hP0 h, ?_, ?_, ?_⟩
  · intro y hy v e; rw [h y hy] at e; cases e
  · unfold UserOffFr UserOffUt
    refine ⟨fun u hu _ _ _ hc => ?_, fun u hu _ _ _ hc => ?_⟩ <;> (rw [h u hu] at hc; cases hc)
  · intro y hy _ _ hc; rw [h y hy] at hc; cases hc

/-- **Boot (9'): `PoolIdx`.** -/
theorem PoolIdx.bootG (C : BootCaps st P OS s) : PoolIdx st OS s := fun y hy p b hc =>
  ⟨(C.idx y hy p b hc).1, fun i hi => by
    rw [vspace.asid_table.eq]; exact (WP.spec_ok _).2 fun e hp => (C.idx y hy p b hc).2 i hi e hp⟩

/-- **Boot (9'): `VcCap`** with no VCPUs. -/
theorem VcCap.bootG (C : BootCaps st P OS s) : VcCap st ∅ OS s := fun y hy v e => absurd e (C.nvc y hy v)

end caps

/-! ## The generalised boot list -/

variable (st) in
/-- **A64-Boot's nine boot items with (1) and (9) generalised** (module docstring); `dsc` is `Tb`'s closure. -/
structure BootItemsG (H : Heap) (Cs OS Tb : Set U64) (Lv : U64 → Nat) (P : capability.Cap → Prop) (s : S) : Prop where
  /-- (1') -/
  tab : BootTab st H Cs OS ∅ ∅ Tb Lv s
  dsc : ∀ p ∈ Tb, Lv p < 3 → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa p o) &&& 3#u64) = 3#u64 →
    wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Tb ∧
      Lv (wa (L.mem s (wa p o) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = Lv p + 1
  sp : SlotPlaced H OS
  ts : TcbSlotsOS H.tcbs OS
  hk : HeapKsOff H (L.ksb s)
  sk : SlotKs OS (L.ksb s)
  vr : VrOK H.omega H.frame H.scs H.scBits OS ∅ ∅ (L.ksb s) ∅
  sb : ∀ t ∈ H.tcbs, sbWordA t ∈ OS
  vw : ∀ t ∈ H.tcbs, L.mem s (wa t 3664#u64) = 0#u64 ∧ L.mem s (runVcpuA t) = 0#u64
  /-- (9') -/
  caps : BootCaps st P OS s

/-- **S1aBoot's column at the generalised boot list** (with `HeapOK H`, for `PoolOff`). -/
theorem BootItemsG.column {Tb : Set U64} {Lv : U64 → Nat} {P : capability.Cap → Prop} {s : S}
    (B : BootItemsG st H Cs OS Tb Lv P s) (hH : HeapOK H) (Pp : Set U64) :
    S1aCase st H Cs OS s ∧ PlaceNU H OS (PoolSet st Pp s) s ∧ PoolNamed st OS s ∧ PoolIdx st OS s ∧
      VsTy st (L.ksb s) (PoolSet st Set.univ s) Tb Lv s ∧ VcOK H.tcbs H.scs H.scBits OS ∅ ∅ ∧
      VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits ∅ ∅ s ∧ KsBridge st H OS ∅ s ∧ VcCap st ∅ OS s ∧
      CapInv st P OS s ∧ UserOffFr st OS s ∧ UbPoolT st ∅ s :=
  ⟨S1aCase.bootG hH B.sp B.ts B.tab, placeNU_bootG hH B.sp B.ts B.tab Pp, PoolNamed.bootG B.tab,
    PoolIdx.bootG B.caps, VsTy.bootG B.tab B.dsc, VcOK.boot B.sb,
    VcTy.boot (fun t ht => (B.vw t ht).1) (fun t ht => (B.vw t ht).2), KsBridge.boot B.hk B.sk B.vr,
    VcCap.bootG B.caps, B.caps.ci, B.caps.uf, UbPoolT.bootG B.tab⟩

end ST
end R
end W7

end

end Fl4ProofsA64.P1
