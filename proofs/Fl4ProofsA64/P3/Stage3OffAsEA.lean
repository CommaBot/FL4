/-
P3 (aarch64, A64-P3 Stage-3 T3 item G3, part 3): **the VSpace-placement rows of the adapter** (G3 freeze table, D
rows `OffAsE` / `hK`, the unmapped page table's `ptr ∉ X` / `ptr ∉ Y`, `PoolIdx`, `mcp`).

* `JStage3A.ptHAll`: every page of the Stage-2 set (`S2PgE X T2`: Stage-2 tables, both pages of each root) and of the
  Stage-1 set (`VsPtA Pp S1 Y`: pools, tables, the windows' private level-1 pages) lies inside an `other` heap object
  (`SetsInHA.pages` / `.roots`).
* **`JStage3A.offAsE`** (`OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 ksb`, by `ptHA_not_asW` over `ptHAll`, `HeapKsOff`) and
  `JStage3A.ksbAligned` (`hK`).
* **`JStage3A.pt_notRootA`**: a page table object (`H ptr = other 12`) is neither page of a Stage-2 root nor a high
  window (`ptr ∉ S2PgE X ∅`'s root part, `ptr ∉ Y`): the roots sit in objects of at least 8 KiB (`SetsInHA.roots`),
  and `HeapOK.disj`. The `ptr ∉ T2` half stays with the "unmap shrinks the ghost" backlog item (T3 note, 21:42Z).
* `S1aPoolCaps.poolIdx` (R2's `poolCaps` gives A64 P1's `PoolIdx`), `JStage3A.mcpBound` (`McpRelA`: MCP words are
  8-bit priorities).

Named premises: none. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3SysPlaceA
import Fl4ProofsA64.P3.ExtVsUnmapA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- A page `r` or `r + 4096` of an 8 KiB root inside an `other` object lies inside that object. -/
theorem root_pageA {H : Heap} (hH : HeapOK H) {r q : U64} {z : Nat} (hq : H q = some (.other z))
    (h1 : q.val ≤ r.val) (h2 : r.val + 8192 ≤ q.val + 2 ^ z) {p : U64} (hp : p = r ∨ p = wa r 4096#u64) :
    q.val ≤ p.val ∧ p.val + 4096 ≤ q.val + 2 ^ z ∧ p.val ≤ r.val + 4096 ∧ r.val ≤ p.val := by
  have hf := hH.fits q _ hq
  simp only [HKind.bits, Nat.reducePow] at hf
  rcases hp with rfl | rfl
  · omega
  · have e4 : (4096#u64 : U64).val = 4096 := rfl
    have e : (wa r 4096#u64).val = r.val + 4096 := by
      rw [wa_val, e4]; exact Nat.mod_eq_of_lt (by omega)
    rw [e]; omega

/-- **A 4 KiB `other` object is no page of an 8 KiB root** (module docstring). -/
theorem notRoot_of12A {H : Heap} (hH : HeapOK H) {ptr : U64} (hp : H ptr = some (.other 12)) {r q : U64} {z : Nat}
    (hq : H q = some (.other z)) (h1 : q.val ≤ r.val) (h2 : r.val + 8192 ≤ q.val + 2 ^ z)
    (hr : ptr = r ∨ ptr = wa r 4096#u64) : False := by
  obtain ⟨g1, g2, g3, g4⟩ := root_pageA hH hq h1 h2 hr
  by_cases e : q = ptr
  · subst e
    rw [hp] at hq
    have hz : z = 12 := by
      have := Option.some.inj hq
      injection this with h
      exact h.symm
    subst hz
    simp only [Nat.reducePow] at h2
    omega
  · have hd := hH.disj q _ ptr _ hq hp e
    simp only [HKind.bits, Nat.reducePow] at hd
    omega

end

section rows
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- Every Stage-2 and Stage-1 page of the relation lies inside an `other` heap object. -/
theorem JStage3A.ptHAll (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    PtHA H (S2PgE Z.X Z.T2 ∪ VsPtA Z.Pp Z.S1 Z.Y) := by
  have P := J.setsInH
  have hH := J.sys.ent.heap
  have rt : ∀ r ∈ Z.X ∪ Z.Y, ∀ q, (q = r ∨ q = wa r 4096#u64) →
      ∃ q' z, H q' = some (.other z) ∧ q'.val ≤ q.val ∧ q.val + 4096 ≤ q'.val + 2 ^ z := by
    intro r hr q hq
    obtain ⟨q', z, hq', h1, h2⟩ := P.roots r hr
    obtain ⟨g1, g2, -, -⟩ := root_pageA hH hq' h1 h2 hq
    exact ⟨q', z, hq', g1, g2⟩
  rintro q (hq | hq)
  · rcases hq with h | ⟨r, hr, e⟩
    · exact P.pages q (Or.inl (Or.inr h))
    · exact rt r (Or.inl hr) q e
  · rcases hq with h | h | ⟨y, hy, e⟩
    · exact P.pages q (Or.inl (Or.inl (Or.inl h)))
    · exact P.pages q (Or.inl (Or.inl (Or.inr h)))
    · exact rt y (Or.inr hy) q (Or.inr e)

/-- **`OffAsE`**: no relation page word is an ASID-table word (module docstring). -/
theorem JStage3A.offAsE (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s) :=
  fun _ _ hj hq => ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw J.ptHAll hq hj

/-- **`hYAs`**: no word of a high-window root's first page is an ASID-table word (`ptHAll` covers the second pages of the
windows' roots; the first page sits in the same `other` heap object, `root_pageA`). -/
theorem JStage3A.yNotAsW (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ y ∈ Z.Y, ∀ j : U64, j.val < 512 → ¬ AsW (L.ksb s) (peAF y j) := by
  intro y hy j hj
  obtain ⟨q', z, hq', h1, h2⟩ := J.setsInH.roots y (Or.inr hy)
  obtain ⟨g1, g2, -, -⟩ := root_pageA J.sys.ent.heap hq' h1 h2 (Or.inl rfl)
  exact ptHA_not_asW J.sys.ent.heap J.ko J.sys.ent.ksw (P := {y})
    (fun p hp => by rw [Set.mem_singleton_iff] at hp; subst hp; exact ⟨q', z, hq', g1, g2⟩) (Set.mem_singleton y) hj

/-- `hK`: the state block is word aligned. -/
theorem JStage3A.ksbAligned (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    Aligned (L.ksb s) :=
  J.toJEntA.vsLeafA.1

/-- **A page-table object is no Stage-2 root page and no high window** (module docstring). -/
theorem JStage3A.pt_notRootA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {ptr : U64} (hp : H ptr = some (.other 12)) :
    (∀ r ∈ Z.X, ptr ≠ r ∧ ptr ≠ wa r 4096#u64) ∧ ptr ∉ Z.Y := by
  have hH := J.sys.ent.heap
  have no : ∀ r ∈ Z.X ∪ Z.Y, ptr = r ∨ ptr = wa r 4096#u64 → False := fun r hr e => by
    obtain ⟨q, z, hq, h1, h2⟩ := J.setsInH.roots r hr
    exact notRoot_of12A hH hp hq h1 h2 e
  exact ⟨fun r hr => ⟨fun e => no r (Or.inl hr) (Or.inl e), fun e => no r (Or.inl hr) (Or.inr e)⟩,
    fun hy => no ptr (Or.inr hy) (Or.inl rfl)⟩

/-- `ptr ∉ S2PgE X ∅`: the root half of the unmapped page table's `ptr ∉ S2PgE X T2`. -/
theorem JStage3A.pt_notS2RootA (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {ptr : U64} (hp : H ptr = some (.other 12)) : ptr ∉ S2PgE Z.X ∅ := by
  rintro (h | ⟨r, hr, e⟩)
  · exact h
  · rcases e with e | e
    · exact (J.pt_notRootA hp).1 r hr |>.1 e
    · exact (J.pt_notRootA hp).1 r hr |>.2 e

/-- `mcp`: every TCB's MCP word is an 8-bit priority (`McpRelA`). -/
theorem JStage3A.mcpBound (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) :
    ∀ y ∈ H.tcbs, (L.mem s (wa y 3440#u64)).val < 256 := by
  intro y hy
  rw [J.tcbs] at hy
  obtain ⟨x, -, hx, -⟩ := J.mcp y hy
  have e : (L.mem s (wa y 3440#u64)).val = x.tcbMcpriority.toNat := hx
  rw [e]
  have h := x.tcbMcpriority.isLt
  first | omega | (simp at h; omega) | (norm_num at h; omega)

end rows

section pool
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **R2's pool caps give A64 P1's `PoolIdx`.** -/
theorem S1aPoolCaps.poolIdxA {H : Heap} {OS Pt Pp : Set U64} {s : S} (h : S1aPoolCaps st H OS Pt Pp s) :
    PoolIdx st OS s := by
  intro y hy p base hc
  obtain ⟨i, hi, hb, hp0, ht⟩ := h.cap y hy p base hc
  have hsh : base.val >>> 9 = i.val := by
    rw [hb, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨by rw [hsh]; exact hi, fun j hj => ?_⟩
  rw [vspace.asid_table.eq, WP.spec_ok]
  intro e hne
  rw [hsh]
  exact congrArg UScalar.val (h.index j i p hj hi hne e ht)

end pool

end

end Fl4ProofsA64.P3
