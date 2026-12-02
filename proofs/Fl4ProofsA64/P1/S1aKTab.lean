/-
P1 (aarch64, A64-S1A gen 25): **the kernel TTBR1 boot tables `Kt` (B2 closed by F1), the tag-2 Assign typing
`VsTy.assign2`, and the `Te`–`H` link `TeH` giving `hR` / `hD`** (Architect ruling on K0: F1; handoff gens 24–25).

**B2 and F1.** `init_high_vspace` copies the kernel's TTBR1 level-0 entries `0 … 510` into a new `HighVSpace` root;
after ASIDPool Assign with tag 2 the root is a `VsTy` level-0 table, so the kernel's level-1 tables (and the tables
below them) must be `Tb` tables, hence `Pt` tables. `DelIn`'s `VrOK.om` puts every `Pt` word in `H.omega`, S1A's
`PtHG` every `Pt` table inside a heap `other` object. F1 (ruled): the static kernel TTBR1 boot tables are **capless
`.other 12` objects of the ghost heap**, outside the untyped regions, the state block (hence the ASID table), the
`OS` slots, the VCPU objects and the user frames. Nothing of `PtHG`, `DelIn`, `ArmDecHyps` or any a64 statement
changes: the decode's table set is `Pt ∪ Kt` over the heap `KtH H Kt` (`H` with the kernel tables).

* **[P] `KTab ar Kt KLv`** (the one new named premise): every kernel TTBR1 level-0 entry `i < 511` that is a table
  descriptor names a table of `Kt`, at kernel level `KLv = 1` — the boot memory the kernel's TTBR1 L1..L3 tables
  live in (fl4-arch-aarch64 mmu.rs:280–311, `KERNEL_L0` / `KERNEL_L1_TOP`; read by vspace.rs:283–297).
  **`KTab.empty`** (an arch with no table entry, e.g. the default `Arch` stub, machine.rs:67).
* **`KtH H Kt`**: `H` with an `other 12` object at every table of `Kt`; **`KtH.empty`** (`KtH H ∅ = H`).
* **`KtOut`** (record): the placement of `Kt` the audit reads — 4 KiB aligned, no wrap, non-null, fresh against
  `H`'s objects and each other, off the nodes and the whole state block, outside every untyped cap's region, off the
  `OS` slots, the VCPU objects `Vc` and the user words `Ub`. **`KtOut.empty`**.
* **The audit** (every invariant of the bundle admits the kernel tables): **`KtOut.addOKP`** (QueueHeapAdd's
  `AddOKP`), **`KtOut.heapOK`**, **`KtOut.osok`**, **`KtOut.ksOff`** (`HeapKsOff`), **`KtOut.ptHG`** (`PtHG` at
  `Pt ∪ Kt`), **`S1aPtCol.addKt`** (`PtCap` / `PtHG` / `HiCap511`), **`SymL.addKt`**, **`SysL.addKt`** (`SysZ` with
  `ValidUntypedA` / `UtRV` — the untyped disjointness — by `KtOut.ut`; `LiveNamed` because no `other` object is live,
  MdbPoolG's `LiveQ.monoK`; the rest over equal sets or a growing heap, as MdbPoolG's `SysL.growO`), **`KtOut.vrOK`**
  (`VrOK` at `Pt ∪ Kt`), **`DelIn.addKt`** (`DelS`, `FinKT` / `TyK` monotone in the table set, `VcTy`), assembled as
  **`KtBundle.addKt`** over the record **`KtBundle`** (`SysL ∧ SymL ∧ DelIn ∧ HeapKsOff ∧ S1aPtCol`; `HeapOK` is
  `DelIn.del.heap`). No invariant needs the kernel tables to be capless (no clause reads a cap naming them); capless
  is a property of the witness (S1aBootK).
* **`VsTy.addZ`** (a table with no table descriptor joins `Tb` at any level) and **`VsTy.assign2`** (the tag-2 pool
  write of ASIDPool Assign: the root `R` joins `Tb` at level 0; its entries `0 … 510` are kernel TTBR1 L0 copies,
  typed by `KTab` and `Kt ⊆ Tb` at `KLv`, its entry 511 its own level-1 table): `VsTy` at `L.wr s w v` over
  `insert R Tb`. With F1, `Tb ⊆ Pt ∪ Kt` is compatible with `PtHG` / `VrOK` (B2's counterexample is gone; the
  non-vacuous instance is S1aBootK's `w1K_assign2`).
* **`TeH H Te Re bits n`** (the authorised `Te`–`H` link, one named case fact of the `hvs` witness): every Stage-2
  object of `Te` is an `other (bits p)` object of the typed heap, and a top-level one (`Re p + 1 = s2lv n`, a
  Stage-2 root) has 13 bits (`STAGE2_VSPACE = 13`, fl4-abi consts.rs:98). **`TeH.hD`** (no object at a 13-bit
  object's upper granule: `HeapOK.disj` / `fits`), `hR` its second half; **`S2DecTy.ofTeH`** (S1aS2Dec's
  `S2DecTy.ofS2Ty` with both); **`S1aDecHyps.ofT`**: S1aPtCol's `S1aDecHyps.of` with the Stage-2 half of `hvs` in
  QueueS2Ty's terms (`S2Ty` + `S2OK` + `TeH`, granules `Gran Te bits ⊆ Pt`), for S1aStepH's `s1aStepH`.

Named premises: **[P] `KTab`** (new). Case facts: `TeH` (new, authorised); `KtOut` is the hypothesis record of the
audit lemmas (the ruled placement of the kernel tables), not a premise of any top.
-/
import Fl4ProofsA64.P1.S1aPtCol
import Fl4ProofsA64.P1.S1aVsUnm
import Fl4ProofsA64.P1.S1aS2Dec
import Fl4ProofsA64.P1.MdbPoolG
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap} {Cs : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

/-! ## The platform contract -/

/-- **The kernel TTBR1 boot tables** (module docstring). -/
structure KTab {A : Type _} (ar : machine.Arch A) (Kt : Set U64) (KLv : U64 → Nat) : Prop where
  /-- **[P]** A kernel TTBR1 level-0 entry `i < 511` (what `init_high_vspace` copies, vspace.rs:283–297) that is a
  table descriptor names a level-1 table of `Kt`: the kernel's TTBR1 L1..L3 tables are static boot memory
  (fl4-arch-aarch64 mmu.rs:280–311), outside every untyped region, the state block, the slots and the user frames. -/
  l0 : ∀ (a : A) (i e : U64), i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok e → (e &&& 3#u64) = 3#u64 →
    wa (e &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Kt ∧ KLv (wa (e &&& vspace.ADDR_MASK) layout.PPTR_BASE) = 1

/-- `KTab` at no kernel table, for an arch with no table descriptor among its kernel level-0 entries. -/
theorem KTab.empty {A : Type _} {ar : machine.Arch A} (KLv : U64 → Nat)
    (h : ∀ (a : A) (i e : U64), i.val < 511 → ar.kernel_ttbr1_entry a 0#u64 i = ok e → (e &&& 3#u64) ≠ 3#u64) :
    KTab ar ∅ KLv :=
  ⟨fun a i e hi he h3 => absurd h3 (h a i e hi he)⟩

/-! ## The heap with the kernel tables -/

/-- **`H` with an `other 12` object at every kernel table** (module docstring). -/
noncomputable abbrev KtH (H : Heap) (Kt : Set U64) : Heap := H.add (· ∈ Kt) (.other 12)

theorem KtH.empty : KtH H ∅ = H := funext fun q =>
  Heap.add_of_not (H := H) (N := (· ∈ (∅ : Set U64))) (kd := .other 12) (q := q) (by simp)

variable (st) in
/-- **The kernel tables' placement** (module docstring; the audit's hypotheses). -/
structure KtOut (H : Heap) (Cs OS Vc Ub Kt : Set U64) (s : S) : Prop where
  al : ∀ q ∈ Kt, q.val % 4096 = 0
  fits : ∀ q ∈ Kt, q.val + 4096 ≤ 2 ^ 64
  nz : ∀ q ∈ Kt, q ≠ 0#u64
  fresh : ∀ q ∈ Kt, ∀ p k, H p = some k → q.val + 4096 ≤ p.val ∨ p.val + 2 ^ k.bits ≤ q.val
  disj : ∀ q ∈ Kt, ∀ q' ∈ Kt, q ≠ q' → q.val + 4096 ≤ q'.val ∨ q'.val + 4096 ≤ q.val
  nodes : ∀ q ∈ Kt, ∀ c ∈ Cs, q.val + 4096 ≤ L.nodeBase s c ∨ L.nodeBase s c + 4288 ≤ q.val
  ks : ∀ q ∈ Kt, q.val + 4096 ≤ (L.ksb s).val ∨ (L.ksb s).val + 788736 ≤ q.val
  ut : ∀ q ∈ Kt, ∀ u ∈ OS, ∀ p b i d, capA st s u = .Untyped p b i d → q.val + 4096 ≤ p.val ∨ p.val + 2 ^ b.val ≤ q.val
  os : ∀ q ∈ Kt, ∀ y ∈ OS, q.val + 4096 ≤ y.val ∨ y.val + 32 ≤ q.val
  vc : ∀ q ∈ Kt, ∀ v ∈ Vc, q.val + 4096 ≤ v.val ∨ v.val + 4096 ≤ q.val
  ub : ∀ q ∈ Kt, ∀ b ∈ Ub, b.val < q.val ∨ q.val + 4096 ≤ b.val

variable {OS Vc Ub Pt Kt : Set U64} {s : S}

theorem KtOut.empty : KtOut st H Cs OS Vc Ub ∅ s :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem two12 : (2 : Nat) ^ (HKind.other 12).bits = 4096 := by simp [HKind.bits]

/-- **QueueHeapAdd's `AddOKP` for the kernel tables.** -/
theorem KtOut.addOKP (X : KtOut st H Cs OS Vc Ub Kt s) : AddOKP st H (· ∈ Kt) (.other 12) Cs s where
  fresh q hq := by
    cases e : H q with
    | none => rfl
    | some k =>
      have := X.fresh q hq q k e
      have := @Nat.one_le_two_pow k.bits
      exfalso; omega
  align q hq := by rw [two12]; exact X.al q hq
  fits q hq := by rw [two12]; exact X.fits q hq
  nz q hq := X.nz q hq
  disjH q hq p kp hp := by rw [two12]; exact X.fresh q hq p kp hp
  disjN q q' hq hq' hne := by rw [two12]; exact X.disj q hq q' hq' hne
  nodes q hq c hc := by rw [two12]; exact X.nodes q hq c hc
  ks q hq := by
    rw [two12]
    rcases X.ks q hq with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

theorem KtOut.hg (X : KtOut st H Cs OS Vc Ub Kt s) : ∀ q k, H q = some k → KtH H Kt q = some k := fun q k hq =>
  (Heap.add_of_not (H := H) (N := (· ∈ Kt)) (kd := .other 12) (q := q)
    (fun hn => by rw [X.addOKP.fresh q hn] at hq; cases hq)).trans hq

/-! ## The audit -/

/-- **`HeapOK` with the kernel tables.** -/
theorem KtOut.heapOK (X : KtOut st H Cs OS Vc Ub Kt s) (hH : HeapOK H) : HeapOK (KtH H Kt) := by
  have A := X.addOKP
  refine ⟨fun q k hq => ?_, fun q k hq => ?_, fun q k hq => ?_, fun q z hq => ?_, fun q k r kr hq hr hne => ?_⟩
  · rcases Heap.add_eq_some.1 hq with ⟨hn, rfl⟩ | ⟨-, hq'⟩
    · exact A.align q hn
    · exact hH.align q k hq'
  · rcases Heap.add_eq_some.1 hq with ⟨hn, rfl⟩ | ⟨-, hq'⟩
    · exact A.fits q hn
    · exact hH.fits q k hq'
  · rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · show 12 < 64; omega
    · exact hH.lt64 q k hq'
  · rcases Heap.add_eq_some.1 hq with ⟨-, h⟩ | ⟨-, hq'⟩
    · cases h
    · exact hH.scmin q z hq'
  · rcases Heap.add_eq_some.1 hq with ⟨e, rfl⟩ | ⟨-, hq'⟩ <;>
      rcases Heap.add_eq_some.1 hr with ⟨e', rfl⟩ | ⟨-, hr'⟩
    · exact A.disjN q r e e' hne
    · exact A.disjH q e r kr hr'
    · exact (A.disjH r e' q k hq').symm
    · exact hH.disj q k r kr hq' hr' hne

/-- **`OSOK` with the kernel tables** (the `Ω` words grow, the frame words and TCBs are equal). -/
theorem KtOut.osok (X : KtOut st H Cs OS Vc Ub Kt s) (hO : OSOK H.tcbs H.omega H.frame OS) :
    OSOK (KtH H Kt).tcbs (KtH H Kt).omega (KtH H Kt).frame OS :=
  hO.mono fun b hb' => by
    rcases hb' with h | ⟨h1, h2⟩
    · left; rw [X.addOKP.tcbs_eq (by simp)]; exact h
    · right; exact ⟨X.addOKP.omega_sub h1, by rw [X.addOKP.frame_eq_other]; exact h2⟩

/-- **`HeapKsOff` with the kernel tables** (they lie off the whole state block). -/
theorem KtOut.ksOff (X : KtOut st H Cs OS Vc Ub Kt s) (hK : HeapKsOff H (L.ksb s)) :
    HeapKsOff (KtH H Kt) (L.ksb s) := by
  refine ⟨fun p k hp hk => ?_, fun p z hp => ?_⟩
  · rcases Heap.add_eq_some.1 hp with ⟨-, rfl⟩ | ⟨-, hp'⟩
    · exact absurd rfl (hk 12)
    · exact hK.1 p k hp' hk
  · rcases Heap.add_eq_some.1 hp with ⟨hn, e⟩ | ⟨-, hp'⟩
    · cases e
      have e12 : (2 : Nat) ^ 12 = 4096 := by norm_num
      rw [e12]
      rcases X.ks p hn with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact hK.2 p z hp'

/-- **`PtHG` at `Pt ∪ Kt`**: the kernel tables are their own `other 12` objects. -/
theorem KtOut.ptHG (X : KtOut st H Cs OS Vc Ub Kt s) (h : PtHG H Pt) : PtHG (KtH H Kt) (Pt ∪ Kt) :=
  PtHG.union (h.grow X.hg) fun q hq =>
    ⟨X.al q hq, q, 12, Heap.add_of_mem (H := H) (N := (· ∈ Kt)) (kd := .other 12) hq, le_refl _, by norm_num⟩

/-- **S1A's page-table column at `Pt ∪ Kt`** (`PtCap` grows with the set, `HiCap511` reads no heap). -/
theorem S1aPtCol.addKt (X : KtOut st H Cs OS Vc Ub Kt s) (C : S1aPtCol st H OS Pt s) :
    S1aPtCol st (KtH H Kt) OS (Pt ∪ Kt) s :=
  ⟨fun y hy p m a v hc => Or.inl (C.cap y hy p m a v hc), X.ptHG C.ph, C.hi⟩

/-- **`SymL` with the kernel tables** (TCBs and SCs are equal). -/
theorem SymL.addKt (X : KtOut st H Cs OS Vc Ub Kt s) (Y : SymL st H Cs s) : SymL st (KtH H Kt) Cs s :=
  ⟨by rw [X.addOKP.tcbs_eq (by simp)]; exact Y.dbg,
    by rw [X.addOKP.tcbs_eq (by simp), X.addOKP.scs_eq (by simp)]; exact Y.yld⟩

set_option maxHeartbeats 4000000 in
/-- **`SysL` with the kernel tables** (module docstring; MdbPoolG's `SysL.growO` without the untyped). -/
theorem SysL.addKt {ia ie : Nat} (X : KtOut st H Cs OS Vc Ub Kt s) (B : SysL st H Cs OS ia ie s) :
    SysL st (KtH H Kt) Cs OS ia ie s := by
  have A := X.addOKP
  have eT : (KtH H Kt).tcbs = H.tcbs := A.tcbs_eq (by simp)
  have eS : (KtH H Kt).scs = H.scs := A.scs_eq (by simp)
  have eR : (KtH H Kt).replies = H.replies := A.replies_eq (by simp)
  have hg := X.hg
  have hV : ValidUntypedA st (KtH H Kt) OS s := by
    intro u hu p' b' i' hcu q k hq
    rcases Heap.add_eq_some.1 hq with ⟨hn, rfl⟩ | ⟨-, hq'⟩
    · have := X.ut q hn u hu p' b' i' false hcu
      rw [two12]; omega
    · exact B.sys.stz.1.2.2.1 u hu p' b' i' hcu q k hq'
  have hUR : UtRV st (KtH H Kt) OS s := by
    intro u hu p' b' i' d' hcu
    obtain ⟨h1, h2⟩ := B.sys.ur u hu p' b' i' d' hcu
    refine ⟨h1, fun hd q k hq hm => ?_⟩
    rcases Heap.add_eq_some.1 hq with ⟨hn, rfl⟩ | ⟨-, hq'⟩
    · exfalso
      have := X.ut q hn u hu p' b' i' d' hcu
      unfold MeetsR at hm
      rw [two12] at hm
      omega
    · exact h2 hd q k hq' hm
  have hLN : LiveNamed st (KtH H Kt) Cs OS ia ie s := fun q k hq hl hia => by
    rcases Heap.add_eq_some.1 hq with ⟨-, rfl⟩ | ⟨-, hq'⟩
    · rcases LiveQ.kind hl hq with h | h | h | h | ⟨z, h⟩ <;> cases h
    · refine B.ln q k hq' (LiveQ.monoK (fun r kr hr hnk => ?_) hl) hia
      rcases Heap.add_eq_some.1 hr with ⟨-, rfl⟩ | ⟨-, hr'⟩
      · exact absurd rfl (hnk 12)
      · exact hr'
  have hVR : ValidReplies st (KtH H Kt) s := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := B.vr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [eS]) <;> (try rw [eR]) <;> assumption
  have h0 : KtH H Kt 0#u64 = H 0#u64 :=
    Heap.add_of_not (H := H) (N := (· ∈ Kt)) (kd := .other 12) (q := 0#u64) fun h => X.nz _ h rfl
  exact ⟨⟨⟨⟨B.sys.stz.1.1, B.sys.stz.1.2.1, hV, B.sys.stz.1.2.2.2.1, B.sys.stz.1.2.2.2.2⟩, B.sys.stz.2.1,
      B.sys.stz.2.2⟩, fun y hy ptr size r x1 x2 x3 x4 hc bits hbt => hg _ _ (B.sys.fr y hy ptr size r x1 x2 x3 x4 hc
      bits hbt), B.sys.cz, hUR⟩, hLN, hVR,
    ⟨h0.trans B.ly.h0, B.ly.ksw, B.ly.idleIn, B.ly.idleScIn, B.ly.idleOff, B.ly.ut0, B.ly.kslo⟩,
    fun y hy => CnOP.grow hg (B.cn y hy), fun y hy hB => B.bh y hy (by rw [eT] at hB; exact hB), B.ci,
    fun y hy => by rw [eS]; exact B.sc y hy, B.ct, B.fo, fun y hy hE => B.ep y hy (by rw [eT] at hE; exact hE),
    fun t ht => B.ipc t (by rw [eT] at ht; exact ht)⟩

/-- A word of `Pt ∪ Kt`'s tables or the ASID table: a `VsR … Pt` word or a kernel-table word (no wrap). -/
theorem KtOut.vsr (X : KtOut st H Cs OS Vc Ub Kt s) {kb b : U64} (hb : VsR kb (Pt ∪ Kt) b) :
    VsR kb Pt b ∨ ∃ q ∈ Kt, ∃ o : U64, o.val < 4096 ∧ o.val % 8 = 0 ∧ b = wa q o ∧ b.val = q.val + o.val := by
  rcases hb with ⟨p, hp | hp, o, ho, h8, rfl⟩ | hb
  · exact Or.inl (Or.inl ⟨p, hp, o, ho, h8, rfl⟩)
  · exact Or.inr ⟨p, hp, o, ho, h8, rfl, wadd_val (by have := X.fits p hp; omega)⟩
  · exact Or.inl (Or.inr hb)

/-- **`VrOK` at `Pt ∪ Kt` over the heap with the kernel tables** (module docstring). -/
theorem KtOut.vrOK (X : KtOut st H Cs OS Vc Ub Kt s) (hvf : ∀ v ∈ Vc, v.val + 4096 ≤ 2 ^ 64)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) (R : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) :
    VrOK (KtH H Kt).omega (KtH H Kt).frame (KtH H Kt).scs (KtH H Kt).scBits OS Vc Ub (L.ksb s) (Pt ∪ Kt) := by
  have A := X.addOKP
  rw [A.frame_eq_other, A.scs_eq (by simp), A.scBits_eq (by simp)]
  have al : ∀ q ∈ Kt, ∀ o : U64, o.val % 8 = 0 → (wa q o).val = q.val + o.val → Aligned (wa q o) :=
    fun q hq o h8 hv => by show (wa q o).val % 8 = 0; rw [hv]; have := X.al q hq; omega
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb c hc => ?_, fun b hb => ?_, fun b hb => ?_,
    fun b hb => ?_, fun b hb o ho => ?_⟩ <;> rcases X.vsr hb with hb | ⟨q, hq, o', ho', h8', rfl, hv⟩
  · exact R.al _ hb
  · exact al q hq o' h8' hv
  · exact A.omega_sub (R.om _ hb)
  · refine ⟨al q hq o' h8' hv, q, .other 12, Heap.add_of_mem (H := H) (N := (· ∈ Kt)) (kd := .other 12) hq,
      Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), ?_, ?_⟩
    · rw [hv]; omega
    · rw [hv, two12]; omega
  · exact R.sg _ hb
  · rintro ⟨-, p, k, hp, -, i1, i2⟩
    have := X.fresh q hq p k hp
    rw [hv] at i1 i2; omega
  · exact R.sc _ hb c hc
  · obtain ⟨z, hz⟩ := hc
    rintro ⟨i1, i2⟩
    rw [Heap.scBits_eq hz] at i2
    have := X.fresh q hq c _ hz
    simp only [HKind.bits] at this
    rw [hv] at i1 i2; omega
  · exact R.os _ hb
  · rintro ⟨y, hy, i1, i2⟩
    have := X.os q hq y hy
    rw [hv] at i1 i2; omega
  · exact R.vc _ hb
  · rintro ⟨v, hv', o2, ho2, -, e⟩
    have := X.vc q hq v hv'
    have hf := hvf v hv'
    have e2 := congrArg UScalar.val e
    rw [hv, wadd_val (by omega)] at e2; omega
  · exact R.ub _ hb
  · intro hu
    have := X.ub q hq _ hu
    rw [hv] at this; omega
  · exact R.ks _ hb o ho
  · intro e
    have := X.ks q hq
    have e2 := congrArg UScalar.val e
    rw [hv, wadd_val (by omega)] at e2; omega

theorem vsr_unionK {kb b : U64} (hb : VsR kb Pt b) : VsR kb (Pt ∪ Kt) b :=
  hb.imp_left (ptw_mono Set.subset_union_left)

/-- **`DelIn` at `Pt ∪ Kt` over the heap with the kernel tables** (module docstring). -/
theorem DelIn.addKt {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}
    (I : DelIn st ar H Cs OS Vc Ub Pt K Ty s) (X : KtOut st H Cs OS Vc Ub Kt s)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) : DelIn st ar (KtH H Kt) Cs OS Vc Ub (Pt ∪ Kt) K Ty s := by
  have A := X.addOKP
  have eT : (KtH H Kt).tcbs = H.tcbs := A.tcbs_eq (by simp)
  have eS : (KtH H Kt).scs = H.scs := A.scs_eq (by simp)
  have eZ : (KtH H Kt).scBits = H.scBits := A.scBits_eq (by simp)
  have eF : (KtH H Kt).frame = H.frame := A.frame_eq_other
  have E := I.del
  refine ⟨⟨E.arch, X.heapOK E.heap, X.osok E.os, by rw [eS, eZ]; exact E.sca, by rw [eT, eS, eZ]; exact E.vc,
      E.dom, E.dcan, fun b hb => A.omega_sub (E.ub b hb), X.vrOK E.vc.fit hkw E.vr, E.wu, E.irq, E.irqSt⟩,
    fun s' a c fin hy hk hc => WP.spec_mono (I.fin s' a c fin hy hk hc) fun _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2.mono fun b hb => vsr_unionK hb, h3⟩,
    fun s1 s2 hy k => I.tyk s1 s2 hy fun b hb => k b (vsr_unionK hb), I.kl, I.kv, I.s2,
    by rw [eT]; exact I.ts, ?_, I.ty, I.irq, I.vcc, I.fu⟩
  rw [eT, eF, eS, eZ]
  have V := I.vty
  exact ⟨fun v hv => ⟨fun o h1 h2 => ⟨((V.obj v hv).1 o h1 h2).1, A.omega_sub ((V.obj v hv).1 o h1 h2).2.1,
      ((V.obj v hv).1 o h1 h2).2.2⟩, (V.obj v hv).2⟩, V.bnd, V.run,
    fun b hb => ⟨(V.usr b hb).out, fun e he => (V.usr b hb).eps e
      (he.imp (fun h => (A.some_ne (by simp)).1 h) fun h => (A.some_ne (by simp)).1 h), (V.usr b hb).sg,
      (V.usr b hb).ks, (V.usr b hb).sc⟩, V.buf, V.ks⟩

/-- **The bundle the kernel tables must not break** (Architect ruling on K0, item 1). -/
structure KtBundle (st : machine.Store S) [L : LawfulStore st] {A : Type _} (ar : machine.Arch A) (H : Heap)
    (Cs OS Vc Ub Pt : Set U64) (K : capability.Cap → Prop) (Ty : S → Prop) (ia ie : Nat) (s : S) : Prop where
  sys : SysL st H Cs OS ia ie s
  sym : SymL st H Cs s
  del : DelIn st ar H Cs OS Vc Ub Pt K Ty s
  hks : HeapKsOff H (L.ksb s)
  col : S1aPtCol st H OS Pt s

/-- **The audit**: the bundle holds with the kernel tables added (module docstring). -/
theorem KtBundle.addKt {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop} {ia ie : Nat}
    (Bd : KtBundle st ar H Cs OS Vc Ub Pt K Ty ia ie s) (X : KtOut st H Cs OS Vc Ub Kt s) :
    KtBundle st ar (KtH H Kt) Cs OS Vc Ub (Pt ∪ Kt) K Ty ia ie s :=
  ⟨SysL.addKt X Bd.sys, SymL.addKt X Bd.sym, DelIn.addKt Bd.del X Bd.sys.ly.ksw, X.ksOff Bd.hks,
    S1aPtCol.addKt X Bd.col⟩

/-! ## `VsTy` with a new table, and across the tag-2 Assign -/

/-- **A table with no table descriptor joins `Tb`** at any level. -/
theorem VsTy.addZ {kb t : U64} {Pp Tb : Set U64} {Lv : U64 → Nat} (h : VsTy st kb Pp Tb Lv s) (ht : t ∉ Tb)
    (l : Nat) (hz : ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → (L.mem s (wa t o) &&& 3#u64) ≠ 3#u64) :
    VsTy st kb Pp (insert t Tb) (Function.update Lv t l) s := by
  have e : ∀ q ∈ Tb, Function.update Lv t l q = Lv q := fun q hq =>
    Function.update_of_ne (fun h => ht (by rw [← h]; exact hq)) _ _
  refine ⟨h.tbl, fun p hp o ho h8 hne => ?_, fun p hp hl o ho h8 h3 => ?_⟩
  · obtain ⟨a1, a2⟩ := h.pool p hp o ho h8 hne
    exact ⟨fun h0 => let ⟨m, lv⟩ := a1 h0; ⟨Set.mem_insert_of_mem _ m, (e _ m).trans lv⟩,
      fun h2 => let ⟨m, lv⟩ := a2 h2; ⟨Set.mem_insert_of_mem _ m, (e _ m).trans lv⟩⟩
  · rcases hp with rfl | hp
    · exact absurd h3 (hz o ho h8)
    · rw [e p hp] at hl ⊢
      obtain ⟨m, lv⟩ := h.desc p hp hl o ho h8 h3
      exact ⟨Set.mem_insert_of_mem _ m, by rw [e _ m]; exact lv⟩

/-- **`VsTy` across the tag-2 pool write of ASIDPool Assign** (module docstring): the root `R` joins `Tb` at level 0;
its entries `0 … 510` are kernel TTBR1 level-0 copies (typed by `KTab` and the kernel tables in `Tb` at `KLv`), its
entry 511 names a level-1 table of `Tb`. -/
theorem VsTy.assign2 {A : Type _} {ar : machine.Arch A} {kb R w v : U64} {Pp Tb : Set U64} {Lv KLv : U64 → Nat}
    (h : VsTy st kb Pp Tb Lv s) (hK : KTab ar Kt KLv) (hKt : ∀ t ∈ Kt, t ∈ Tb ∧ Lv t = KLv t)
    (hroot : ∀ o : U64, o.val < 4088 → o.val % 8 = 0 → (L.mem s (wa R o) &&& 3#u64) = 3#u64 →
      ∃ (a : A) (i : U64), i.val < 511 ∧ ar.kernel_ttbr1_entry a 0#u64 i = ok (L.mem s (wa R o)))
    (h511 : (L.mem s (wa R 4088#u64) &&& 3#u64) = 3#u64 →
      wa (L.mem s (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE ∈ Tb ∧
        Lv (wa (L.mem s (wa R 4088#u64) &&& vspace.ADDR_MASK) layout.PPTR_BASE) = 1)
    (hR : R ∈ Tb → Lv R = 0) (hv2 : (v &&& 3#u64) = 2#u64) (hvR : (v &&& ~~~3#u64) = R)
    (hwA : ¬ AsW kb w) (hwT : ¬ PtW (insert R Tb) w) (hal : Aligned w)
    (hall : ∀ b, VsR kb (insert R Tb ∪ Pp) b → Aligned b) :
    VsTy st kb Pp (insert R Tb) (Function.update Lv R 0) (L.wr s w v) := by
  have e : ∀ q ∈ Tb, Function.update Lv R 0 q = Lv q := fun q hq => by
    by_cases hq' : q = R
    · subst hq'; simp [hR hq]
    · exact Function.update_of_ne hq' _ _
  have rd : ∀ b, VsR kb (insert R Tb ∪ Pp) b → b ≠ w → L.mem (L.wr s w v) b = L.mem s b := fun b hb hne =>
    L.mem_wr_ne hal (hall b hb) fun hv => hne (UScalar.eq_of_val_eq hv).symm
  refine ⟨fun o h1 h2 h8 hne => ?_, fun p hp o ho h8 hne => ?_, fun p hp hl o ho h8 h3 => ?_⟩
  · have hA : AsW kb (wa kb o) := ⟨o, h1, h2, h8, rfl⟩
    have hn : wa kb o ≠ w := fun ew => hwA (ew ▸ hA)
    rw [rd _ (Or.inr hA) hn] at hne ⊢
    exact h.tbl o h1 h2 h8 hne
  · have hW : VsR kb (insert R Tb ∪ Pp) (wa p o) := Or.inl ⟨p, Or.inr hp, o, ho, h8, rfl⟩
    by_cases ew : wa p o = w
    · rw [ew, L.mem_wr_same hal]
      refine ⟨fun h0 => ?_, fun _ => ?_⟩
      · exfalso; rw [hv2] at h0; have := congrArg UScalar.val h0; simp at this
      · rw [hvR]; exact ⟨Set.mem_insert _ _, by simp⟩
    · rw [rd _ hW ew] at hne ⊢
      obtain ⟨a1, a2⟩ := h.pool p hp o ho h8 hne
      exact ⟨fun h0 => let ⟨m, lv⟩ := a1 h0; ⟨Set.mem_insert_of_mem _ m, (e _ m).trans lv⟩,
        fun h2 => let ⟨m, lv⟩ := a2 h2; ⟨Set.mem_insert_of_mem _ m, (e _ m).trans lv⟩⟩
  · have hW : VsR kb (insert R Tb ∪ Pp) (wa p o) := Or.inl ⟨p, Or.inl hp, o, ho, h8, rfl⟩
    have hT : PtW (insert R Tb) (wa p o) := ⟨p, hp, o, ho, h8, rfl⟩
    have ew : wa p o ≠ w := fun ew => hwT (ew ▸ hT)
    rw [rd _ hW ew] at h3 ⊢
    by_cases hpR : p = R
    · subst hpR
      have hu : Function.update Lv p 0 p = 0 := by simp
      rw [hu]
      by_cases h88 : o.val < 4088
      · obtain ⟨a, i, hi, he⟩ := hroot o h88 h8 h3
        obtain ⟨m, kl⟩ := hK.l0 a i _ hi he h3
        obtain ⟨m', lv⟩ := hKt _ m
        exact ⟨Set.mem_insert_of_mem _ m', by rw [e _ m', lv, kl]⟩
      · have h48 : (4088#u64 : U64).val = 4088 := by simp
        have eo : o = 4088#u64 := UScalar.eq_of_val_eq (by rw [h48]; omega)
        subst eo
        obtain ⟨m, lv⟩ := h511 h3
        exact ⟨Set.mem_insert_of_mem _ m, by rw [e _ m, lv]⟩
    · have hp' : p ∈ Tb := hp.resolve_left hpR
      rw [e p hp'] at hl ⊢
      obtain ⟨m, lv⟩ := h.desc p hp' hl o ho h8 h3
      exact ⟨Set.mem_insert_of_mem _ m, by rw [e _ m]; exact lv⟩

/-! ## The `Te`–`H` link and `hR` / `hD` -/

/-- The kernel tables are `other 12` objects of `KtH H Kt`. -/
theorem KtH.kt {Kt : Set U64} : ∀ t ∈ Kt, KtH H Kt t = some (.other 12) := fun _ ht => Heap.add_of_mem ht

/-- **`hD` from the heap**: no Stage-2 object starts at a 13-bit object's upper granule (`HeapOK.disj` / `fits`). -/
theorem TeH.hD {Te : Set U64} {Re bits : U64 → Nat} {n : U64} (hH : HeapOK H) (h : TeH H Te Re bits n) :
    ∀ p ∈ Te, bits p = 13 → wa p 4096#u64 ∉ Te := by
  intro p hp h13 hq
  have e1 := (h p hp).1
  have e2 := (h _ hq).1
  have hf := hH.fits p _ e1
  simp only [HKind.bits, h13] at hf
  norm_num at hf
  have h4 : (4096#u64 : U64).val = 4096 := by simp
  have hv : (wa p 4096#u64).val = p.val + 4096 := by rw [wadd_val (by rw [h4]; omega), h4]
  have hne : p ≠ wa p 4096#u64 := fun e => by have := congrArg UScalar.val e; omega
  have hd := hH.disj p _ _ _ e1 e2 hne
  simp only [HKind.bits, h13] at hd
  rw [hv] at hd
  have h1 := @Nat.one_le_two_pow (bits (wa p 4096#u64))
  generalize (2 : Nat) ^ bits (wa p 4096#u64) = Z at hd h1
  norm_num at hd
  omega

/-- **S1aS2Dec's `S2DecTy.ofS2Ty` with `hR` / `hD` from `TeH`.** -/
theorem S2DecTy.ofTeH {n : U64} {Pp Hr Te : Set U64} {Re bits : U64 → Nat} (hH : HeapOK H)
    (h : S2Ty st n Pp Hr Te Re bits s) (hS : S2OK Te bits Hr) (hT : TeH H Te Re bits n) :
    S2DecTy st Pp (Gran Te bits) (s2gRe Te Re) n s :=
  S2DecTy.ofS2Ty h hS (fun r hr => (hT r hr).2) (TeH.hD hH hT)

/-- The active R2 typings supply the decoder witness over reachable tables. -/
theorem S1aR2.hvs {Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
    (h : S1aR2 st H OS Pp Tb Hr Te Kt Lv Re bits n s)
    (hp : Pp ⊆ Pt) (ht : Tb ⊆ Pt) (he : Gran Te bits ⊆ Pt) (hs : S2OK Te bits Hr) :
    ∃ (Pp' Tb' : Set U64) (Lv' : U64 → Nat) (Hr' Te' : Set U64) (Re' bits' : U64 → Nat),
      Pp' ⊆ Pt ∧ Tb' ⊆ Pt ∧ Gran Te' bits' ⊆ Pt ∧ VsTy st (L.ksb s) Pp' Tb' Lv' s ∧
      NoTag3 st Pp' s ∧ HighRoot511 st Pp' s ∧ S2Ty st n Pp' Hr' Te' Re' bits' s ∧
      S2OK Te' bits' Hr' ∧ TeH H Te' Re' bits' n := by
  have hPools : PoolSet st Pp s ⊆ Pt := fun _ hpool => hp hpool.1
  have hHeap : TeH H (S2Rt st (PoolSet st Pp s) Te Re bits s) Re bits n := fun p hp' => h.heap p hp'.1
  refine ⟨PoolSet st Pp s, _, Lv, Hr, _, Re, bits, hPools, VsRt_sub.trans ht,
    (gran_mono S2Rt_sub).trans he, h.stage1.sub, ?_, ?_, h.stage2.sub, S2OK.sub hs S2Rt_sub, hHeap⟩
  · intro p hp' o ho h8 hn h3
    rcases h.stage2.tag p hp' o ho h8 hn with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at h3 <;> exact (by decide : _ ≠ _) h3
  · intro p hp' o ho h8 hn h2
    rcases h.stage2.tag p hp' o ho h8 hn with ⟨e, -⟩ | ⟨_, hr⟩ | ⟨e, -⟩
    · rw [e] at h2
      exact ((by decide : _ ≠ _) h2).elim
    · exact h.stage2.hi _ hr
    · rw [e] at h2
      exact ((by decide : _ ≠ _) h2).elim

section dec
variable {Rp Nt : Set U64} {ia ie : Nat}

/-- **`S1aDecHyps.of` with the Stage-2 half of `hvs` in QueueS2Ty's terms** (module docstring; `S2DecTy.ofTeH`). -/
theorem S1aDecHyps.ofT {n : U64} {cap : capability.Cap} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (mcp : ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256) (cs : L.mem s (scA (L.curW s)) ≠ 0#u64)
    (fh : ∀ t, cap = .Thread t → NullOrEp H (capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER)))
    (hvs : ∃ (Pp Tb : Set U64) (Lv : U64 → Nat) (Hr Te : Set U64) (Re bits : U64 → Nat), Pp ⊆ Pt ∧ Tb ⊆ Pt ∧
      Gran Te bits ⊆ Pt ∧ VsTy st (L.ksb s) Pp Tb Lv s ∧ NoTag3 st Pp s ∧ HighRoot511 st Pp s ∧
      S2Ty st n Pp Hr Te Re bits s ∧ S2OK Te bits Hr ∧ TeH H Te Re bits n)
    (C : S1aPtCol st H OS Pt s) (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (hks : HeapKsOff H (L.ksb s)) (hcap : obj.Slot.cap st slot s = ok cap) (hdf : DevFrAl st OS s) :
    S1aDecHyps st H Pt n s cap :=
  let ⟨Pp, Tb, Lv, _, Te, Re, bits, h1, h2, h3, ty, hN, hHi, h2t, hS, hT⟩ := hvs
  S1aDecHyps.of mcp cs fh ⟨Pp, Tb, Lv, Gran Te bits, s2gRe Te Re, h1, h2, h3, ty, hN, hHi,
    S2DecTy.ofTeH P.heap h2t hS hT⟩ C P B hks hcap hdf

end dec

end ST
end R
end W7

end

end Fl4ProofsA64.P1
