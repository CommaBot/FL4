/-
P3 (aarch64, A64-P3 S3 gen 22, ruling 20:56Z item 3, (S3-a)): **`TabOffA` at `w1`** — a non-vacuous witness of the
Stage-1 maps' decode-site hypothesis (`P3/VsTabJA`) over A64-Boot's post-`create_root_task` state, whose relation has
the four Stage-1 tables `w1Tb` (root `VSb`, `L1b`, `L2b`, `L3b`; `P1/BootW1`). At `w0` it is vacuous (`tabOff_w0A`).

* `W1OffA w`: `w` is below the root page `VSb`, between it and `L1b`, or above `L3b`'s page — no word of the tables.
* `w1_tcbOffA` / `w1_scOffA` / `w1_nodeOffA`: a TCB's words (`IdleT` below `RRb`, the root TCB `RTb`, whose page ends at
  `L1b`), an SC's words (the idle SCs below `RRb`, the root SC `SCb` right above `L3b`), and the nodes' words (in the
  kernel-state block, below `RRb` by `BootLay1.kbR`) are `W1OffA`.
* **`tabOff_w1A`**: every table of `w1Tb` satisfies `TabOffA (w1ZA kb ib nc) (w1MA ib nc) S1`: each `FootA` word at
  `{w1ZA with S1 := ∅}` (the slots by `slotW_valA` / `w1ThA_cases` — the root CNode below `VSb`, the root TCB's 7
  slots, the boot objects below `RRb`; the nodes, IRQ, global and ASID-table words in the block; the pool page
  `PLb`; no VCPU, window or Stage-2 word) is `W1OffA`, and no related object (`RelPA`: `w1ThA`'s objects, the TCBs,
  the renamed SCs — `idle_sc_ptr` is below `RRb` —, the pool) is named `specPtr p`.

Hypotheses: `hL`, `hK`, `P` (the boot layout, as `w1_jEntA`). No named premise. New module; no existing statement
changed.
-/
import Fl4ProofsA64.P3.JEntW1A
import Fl4ProofsA64.P3.VsTabJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

theorem waV_A {t K : U64} (h : t.val + K.val < 2 ^ 64) : (wa t K).val = t.val + K.val := by
  rw [wa_valm]; exact Nat.mod_eq_of_lt h

/-- A word off `w1`'s Stage-1 tables' pages (module docstring). -/
def W1OffA (w : U64) : Prop := w.val < VSb ∨ (VSb + 4096 ≤ w.val ∧ w.val < L1b) ∨ L3b + 4096 ≤ w.val

section
variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw

variable (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) (P : BootLay1 kb ib nc)

include P in
theorem w1_tcbOffA {t K : U64} (ht : t ∈ (w1H kb ib nc).tcbs) (hK4 : K.val < 4096) : W1OffA (wa t K) := by
  have h2 := P.ibR
  unfold W1OffA
  rcases w1H_tcbs P ht with ⟨c, hc, e⟩ | e
  · rw [waV_A (by omega)]; left; omega
  · rw [waV_A (by omega)]; right; left; omega

include hL P in
theorem w1_scOffA {c K : U64} (hc : c ∈ (w1H kb ib nc).scs) (hK4 : K.val < 4096) : W1OffA (wa c K) := by
  have h2 := P.ibR
  unfold W1OffA
  rcases w1H_scs P hc with ⟨hb, -⟩ | ⟨e, -⟩
  · obtain ⟨c', hc', rfl⟩ := bootC_of (kb := kb) hL hb
    have := idleSA_val' hL hc'
    rw [waV_A (by omega)]; left; omega
  · rw [waV_A (by omega)]; right; right; omega

include P in
theorem w1_nodeOffA {c o : U64} (hc : c.val < nc) (ho : o.val < 4288) : W1OffA (bL.nodeAt S1 c o) := by
  have h1 := P.kbR
  have h128 := P.w0.nc128
  have hv := nodeAt_bv (r := r) (now := now) (mt := mt) P.w0 (c := c) (o := o) (by omega) ho
  left
  show (bL.nodeAt (bootS kb ib nc r now mt) c o).val < _
  rw [hv]; omega

set_option maxHeartbeats 1000000 in
include hL hK P in
/-- **`TabOffA` at `w1`** (module docstring). -/
theorem tabOff_w1A {p : U64} (hp : p ∈ w1Tb) : TabOffA (L := bL) (w1ZA kb ib nc) (w1MA ib nc) S1 p := by
  have h1 := P.kbR; have h2 := P.ibR; have hkw := P.w0.kbw; have h128 := P.w0.nc128
  have hks : bL.ksb S1 = kb := rfl
  have hpv : p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := w1Tb_val hp
  refine ⟨fun i hi hF => ?_, fun q hq e => ?_⟩
  · have hb := peAF_valA (p := p) (by rcases hpv with e | e | e | e <;> omega) hi
    generalize hbw : peAF p i = b at hF hb
    have key : ∀ w : U64, W1OffA w → w = b → False := by
      intro w hw e; subst e; unfold W1OffA at hw; rcases hpv with e | e | e | e <;> omega
    cases hF with
    | slot y w hy hw =>
      obtain ⟨q, k, j, hq, hs, hyv, htj⟩ := slotW_valA (w1_placeA hL hK P) hy
      have hy32 : y.val + 32 ≤ VSb ∨ (VSb + 4096 ≤ y.val ∧ y.val + 32 ≤ L1b) ∨
          (L3b + 4096 ≤ y.val ∧ y.val + 32 < 2 ^ 64) := by
        rcases w1ThA_cases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hF, rfl⟩ | hb0
        · rw [show (ObjKindA.cnode 13).size = 262144 from rfl] at hs
          rw [vRR] at hyv; left; omega
        · have := htj rfl
          rw [vRT] at hyv; right; left; omega
        · rw [show (ObjKindA.other 4096).size = 4096 from rfl] at hs
          unfold FrPg at hF; omega
        · have := (bootTh_ltA hL hK P hb0).1; left; omega
      have e8 : (8#u64 : U64).val = 8 := rfl
      have e16 : (16#u64 : U64).val = 16 := rfl
      have e24 : (24#u64 : U64).val = 24 := rfl
      refine key _ ?_ rfl
      unfold W1OffA
      rcases hw with rfl | rfl | rfl | rfl
      · omega
      all_goals rw [waV_A (by omega)]; omega
    | nslot w h =>
      cases h with
      | node c w hc hw =>
        have hc' : c.val < nc := hc
        rcases hw with rfl | rfl | rfl | rfl <;> exact key _ (w1_nodeOffA P hc' (by simp [layout.node.CUR_THREAD,
          layout.node.IDLE_THREAD, layout.node.CUR_SC, layout.node.IDLE_SC])) rfl
      | cur w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (w1_nodeOffA P hc' (by simp [layout.node.SCHED_ACTION,
          layout.node.CUR_TIME])) rfl
      | cur2 w hw =>
        have hc' : (bL.cpu S1).val < nc := hL.nc0
        rcases hw with rfl | rfl <;> exact key _ (w1_nodeOffA P hc' (by simp [layout.node.CONSUMED,
          layout.node.REPROGRAM])) rfl
      | tcb t w ht hw =>
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact key _ (by rw [stA_eq]; exact w1_tcbOffA P ht (by simp)) rfl
        all_goals exact key _ (w1_tcbOffA P ht (by simp)) rfl
      | tcb2 t w ht hw => rcases hw with rfl | rfl <;> exact key _ (w1_tcbOffA P ht (by simp)) rfl
      | sc c hc => exact key _ (w1_scOffA hL P hc (by simp)) rfl
      | sc2 c hc => exact key _ (w1_scOffA hL P hc (by simp)) rfl
      | vcpu v w hv => exact absurd hv (Set.notMem_empty _)
      | irq j hj =>
        refine key _ ?_ rfl
        rw [hks]; unfold W1OffA; rw [irqWordA_val hK.fit hj]; left; omega
      | glob w hw =>
        refine key _ ?_ rfl
        have e8 : (8#u64 : U64).val = 8 := rfl
        have e16 : (16#u64 : U64).val = 16 := rfl
        rw [hks] at hw; unfold W1OffA
        rcases hw with rfl | rfl <;> rw [waV_A (by omega)] <;> omega
      | vs w hw =>
        cases hw with
        | asid hi hh =>
          refine key _ ?_ rfl
          unfold W1OffA; rw [hks, atAF_valA hkw hh]; left; omega
        | pool q lo hq hl =>
          have e : q.val = PLb := hq
          refine key _ ?_ rfl
          unfold W1OffA; rw [peAF_valA (by omega) hl]; right; left; omega
        | pt q j hq _ => exact absurd hq (Set.notMem_empty _)
        | high y j hy _ => exact absurd hy (Set.notMem_empty _)
      | ext w hw => exact extFoot_emptyE hw
  · have hpq : ∀ x : U64, specPtr x = specPtr p → x.val = p.val := fun x h => by rw [specPtr_inj h]
    rcases hq with ⟨q', hth, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨v, hv, -⟩ | ⟨x, hx, -⟩ | ⟨x, hx, -⟩ |
      ⟨q', hq', rfl⟩ | ⟨q', hq', -⟩ | ⟨q', hq', -⟩
    · have he := hpq q' e
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hth
      rcases w1ThA_cases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨hF, -⟩ | hb0
      · rw [vRR] at he; rcases hpv with h | h | h | h <;> omega
      · rw [vRT] at he; rcases hpv with h | h | h | h <;> omega
      · unfold FrPg at hF; rcases hpv with h | h | h | h <;> omega
      · have := (bootTh_ltA hL hK P hb0).1; rcases hpv with h | h | h | h <;> omega
    · have he := hpq t e
      rcases w1H_tcbs P ht with ⟨c, hc, e'⟩ | e' <;> rcases hpv with h | h | h | h <;> omega
    · unfold scRenA at e
      split_ifs at e
      · have := specPtr_eq_idleSc.1 e.symm; rcases hpv with h | h | h | h <;> omega
      · have he := hpq c e
        rcases w1H_scs P hc with ⟨hb, -⟩ | ⟨e', -⟩
        · obtain ⟨c', hc', rfl⟩ := bootC_of (kb := kb) hL hb
          have := idleSA_val' hL hc'
          rcases hpv with h | h | h | h <;> omega
        · rcases hpv with h | h | h | h <;> omega
    · exact absurd hv (Set.notMem_empty _)
    · exact absurd hx (Set.notMem_empty _)
    · exact absurd hx (Set.notMem_empty _)
    · have he := hpq q' e
      have e' : q'.val = PLb := hq'
      rcases hpv with h | h | h | h <;> omega
    · exact absurd hq' (Set.notMem_empty _)
    · exact absurd hq' (Set.notMem_empty _)

end

end

end Fl4ProofsA64.P3
