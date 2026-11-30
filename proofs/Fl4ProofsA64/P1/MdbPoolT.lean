/-
P1 (aarch64, gen 129): **ASIDControl MakePool, the ASID-table word** (Architect ruling of gen 129, item 4, option
(a) at 23:39Z; crates/fl4-core/src/arch/aarch64/vspace.rs 1227 `set_asid_table(s, i, frame)`, the table at
`ks::ASID_TABLE` = 772352, `N_ASID_POOLS` = 128 entries, crates/fl4-core/src/layout.rs 166–169).

The ruling widens the state-block clause of QueueRetype's `RegionOffNodes` (hence MdbUZD's `KsOffA`) to the whole
`ks::SIZE` = 788736 (`ASID_TABLE` 772352 + `NUM_ASID_POOLS·8` 16384), and with it MdbLive's `A64Layout.ksw` (the block
does not wrap). Then every RAM untyped region misses the ASID-table words, so MakePool's region drop keeps the `Ω`
object holding them, and the table write is a `SysL.dfT` step with the word as its `Bw` word:

* **`word_write.sysL`**: one aligned `Ω \ Sg` word off the `OS` slots written keeps `SysL ∧ SymL` (MdbAsidA's
  `pool_write.sysL` without its pool-word record: the same `SysL.dfT` instance).
* **`vspace.set_asid_table.sysL`**: the table write (QueueVsPool's `set_asid_table.as`: one `AsW` word).
* **`AsW.poolH`**: the `AsW` words' placement (`Ω`, off `Sg`, off the `OS` slots: MdbDelIn's `VrOK` over `VsR ⊇ AsW`
  at the decode's heap) carried to MakePool's heap `PoolH (H.drop (RegionD H p (p + 2^sb))) p sb` and the slot set
  `OffR`: off the region by the widened `KsOffA` and `ksw` (QueueHeapDrop's `Heap.omega_drop`), kept by the pool
  object (fresh at `p`).

Named premises: none. Case facts: none new (the ruled widening of `RegionOffNodes` / `A64Layout.ksw`).
-/
import Fl4ProofsA64.P1.MdbPoolI
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs : Set U64} {Ac : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS : Set U64} {ia ie : Nat}

set_option maxHeartbeats 2000000 in
/-- **One `Ω \ Sg` word off the `OS` slots written keeps `SysL ∧ SymL`** (module docstring). -/
theorem word_write.sysL (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S} {b v : U64}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s) (hom : b ∈ H.omega)
    (hsg : b ∉ H.frame) (hos : ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32))
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) :
    SysL st H Cs OS ia ie (L.wr s b v) ∧ SymL st H Cs (L.wr s b v) := by
  have q := h.1.choose_spec.choose_spec
  have w : WritesIn st s (L.wr s b v) (· = b) := writesIn_wr (show Aligned b from hom.1)
  have hBw : ∀ b', b' = b → b' ∈ H.omega ∧ b' ∉ H.frame := fun b' e => e ▸ ⟨hom, hsg⟩
  have lvN : LvF st H.tcbs Cs H.replies H.scs H.ntfns LvX.none s (L.wr s b v) :=
    LvF.ofCwN (LvC.of_blk h) w fun b' _ hb' => Or.inl (Or.inr (hBw b' hb'))
  exact SysL.dfT (Ko := ∅) (Bw := (· = b)) hH hO h.bxi (Or.inr lvN)
    (fun _ h => absurd h (Set.notMem_empty _)) (fun b' hb' => Or.inl (hBw b' hb'))
    (fun y hy b' h1 h2 e => hos y hy (by rw [← e]; exact ⟨h1, h2⟩)) B Y (DFB.ofBw (LvC.of_blk h) w hBw)
    (B.ipc.keep (IbK.of_w q.tcbs w fun y hy e => ib_out q hy (q.omega _ hom) e))

/-- **The ASID-table write keeps `SysL ∧ SymL`** when the table words are `Ω \ Sg` words off the `OS` slots. -/
theorem vspace.set_asid_table.sysL (hH : HeapOK H) (hO : OSOK H.tcbs H.omega H.frame OS) {s : S}
    (h : BlkOK st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s)
    (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s) (hi v : U64)
    (hw : ∀ b, AsW (L.ksb s) b → b ∈ H.omega ∧ b ∉ H.frame ∧ ∀ y ∈ OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32)) :
    vspace.set_asid_table st s hi v ⦃ s' => SysL st H Cs OS ia ie s' ∧ SymL st H Cs s' ⦄ :=
  WP.spec_mono (vspace.set_asid_table.as s hi v) fun s1 ⟨o, h1, h2, h3, e⟩ => by
    subst e
    obtain ⟨a1, a2, a3⟩ := hw _ ⟨o, h1, h2, h3, rfl⟩
    exact word_write.sysL hH hO h a1 a2 a3 B Y

/-- **The ASID-table words' placement over MakePool's heap** (module docstring). -/
theorem AsW.poolH {kb p sb : U64} (hRin : RegionIn H p.val (p.val + 2 ^ sb.val))
    (hks : kb.val + 788736 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ kb.val) (hkw : kb.val + 788736 ≤ 2 ^ 64)
    (hfr : (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p = none)
    (hv : ∀ b, AsW kb b → b ∈ H.omega ∧ b ∉ H.frame ∧ ¬ InOS OS b) :
    ∀ b, AsW kb b → b ∈ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).omega ∧
      b ∉ (PoolH (H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) p sb.val).frame ∧
      ∀ y ∈ OffR p.val (p.val + 2 ^ sb.val) OS, ¬ (y.val ≤ b.val ∧ b.val < y.val + 32) := by
  intro b hb
  obtain ⟨om, sg, os⟩ := hv b hb
  obtain ⟨o, h1, h2, h3, rfl⟩ := hb
  have hbv : (wa kb o).val = kb.val + o.val := wadd_val (by omega)
  have hD : OffDrop H (RegionD H p.val (p.val + 2 ^ sb.val)) (wa kb o) := fun q k hq hR hin => by
    obtain ⟨i1, i2⟩ := RegionD.inside hRin hq hR
    have g1 := hin.1; have g2 := hin.2
    rw [hbv] at g1 g2
    have := @Nat.one_le_two_pow k.bits
    rcases hks with g | g <;> omega
  obtain ⟨ha, q, k, hq, hk, hin⟩ := Heap.omega_drop om hD
  refine ⟨⟨ha, q, k, (Heap.add_of_not (H := H.drop (RegionD H p.val (p.val + 2 ^ sb.val))) (N := (· = p))
    (kd := .other sb.val) (q := q) (fun e : q = p => by rw [e, hfr] at hq; cases hq)).trans hq, hk, hin⟩,
    fun hf => ?_, fun y hy hyb => os ⟨y, hy.1, hyb⟩⟩
  obtain ⟨ha', q', k', hq', hk', hin'⟩ := hf
  rcases Heap.add_eq_some.1 hq' with ⟨-, rfl⟩ | ⟨-, hq''⟩
  · rcases hk' with h | ⟨z, h⟩ | ⟨h, -⟩ <;> cases h
  · exact sg (Heap.frame_drop_sub ⟨ha', q', k', hq'', hk', hin'⟩)

end ST
end R
end W7

end

end Fl4ProofsA64.P1
