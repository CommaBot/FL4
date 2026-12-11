/-
P1 (aarch64, A64-P1 completion, stage 1 (b)): **`SymL` at the boot witnesses**.

* `w0`: each core's debug list is its idle thread alone (`DEBUG_TCBS` non-null, so `SymL.empty` does not apply);
  no yield link.
* `w1`: core 0's list is `idle₀ → root` (head insertion), the other cores' lists their idle threads; no yield link.
* `w1K`: `SymL.addKt`.

Named premises: none.
-/
import Fl4ProofsA64.P1.BootW1Bxi
import Fl4ProofsA64.P1.S1aBootK

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST
namespace BootWit

noncomputable section

variable {kb ib r now mt sl : U64} {nc : Nat} {uw : U64 → U64}

set_option hygiene false in
local notation "S1" => w1S kb ib nc r now mt sl uw
set_option hygiene false in
local notation "S0" => bootS kb ib nc r now mt
set_option hygiene false in
local notation "H1" => w1H kb ib nc

theorem bwv_core {c : U64} (h : c.val < 2 ^ 64) : bwv c.val = c := UScalar.eq_of_val_eq (wv h)

/-- The head of core `c`'s debug list at `w0` is its idle TCB, whose affinity is `c`. -/
theorem boot_head (P : BootLay kb ib nc) {c : U64} (hc : c ∈ bootCs nc) :
    bL.mem S0 (bL.nodeAt S0 c layout.node.DEBUG_TCBS) = bwv (ib.val + c.val * 8192) ∧
      bL.mem S0 (affA (bwv (ib.val + c.val * 8192))) = c := by
  refine ⟨node_t P hc debug_val (Or.inr (Or.inr rfl)), ?_⟩
  have h : c.val < nc := hc
  exact (((bootS_mem P _).trans (tcbM (K := 3520#u64) P h (idT_v P h) (by simp))).trans (by simp [tcbW])).trans
    (bwv_core (by scalar_tac))

/-- **`SymL` at the pre-user boot state.** -/
theorem boot_symL (P : BootLay kb ib nc) : SymL bst (bootH kb ib nc) (bootCs nc) S0 := by
  refine ⟨⟨fun y hy h => absurd (m_dn P hy) h, fun y hy h => absurd (m_dp P hy) h, fun c hc _ => ?_,
      fun y hy h => absurd (m_dn P hy) h⟩,
    ⟨fun c hc h => absurd (m_scYf P hc) h, fun t ht h => absurd (m_yield P ht) h⟩⟩
  obtain ⟨hd, ha⟩ := boot_head (r := r) (now := now) (mt := mt) P hc
  rw [hd]
  exact ⟨m_dp P (idT_mem P hc), ha⟩

/-- The only non-null `DEBUG_NEXT` at `w1` is `idle₀`'s, naming the root TCB. -/
theorem w1_dn_cases (P : BootLay1 kb ib nc) {y : U64} (hy : y ∈ (H1).tcbs) (h : bL.mem S1 (dnA y) ≠ 0#u64) :
    y = ib ∧ bL.mem S1 (dnA y) = bwv RTb := by
  have hw := P.w0.ibw
  have hn := P.w0.nc0
  rcases w1T P hy with ht | rfl
  · by_cases e : y.val = ib.val
    · have v : (dnA y).val = y.val + 3576 := wadd_val (by simp; omega)
      have h0 := P.w0.ib4k
      exact ⟨UScalar.eq_of_val_eq e, (w1S_m (a := dnA y) (by show (dnA y).val % 8 = 0; omega)).trans (w1M_dn0 P (by omega))⟩
    · refine absurd ?_ h
      exact (w1_tI P ht (K := 3576#u64) (by simp) (fun h' => absurd h' e)).trans (m_dn P.w0 ht)
  · exact absurd ((w1_tR P (K := 3576#u64) (by simp)).trans (by simp [rtW])) h

theorem w1_root_dp (P : BootLay1 kb ib nc) : bL.mem S1 (dpA (bwv RTb)) = ib :=
  (w1_tR P (K := 3584#u64) (by simp)).trans (by simp [rtW])

theorem w1_idle_dp (P : BootLay1 kb ib nc) {t : U64} (ht : t ∈ (bootH kb ib nc).tcbs) :
    bL.mem S1 (dpA t) = 0#u64 :=
  (w1_tI P ht (K := 3584#u64) (by simp) (fun _ => by simp)).trans (m_dp P.w0 ht)

theorem w1_ib_mem (P : BootLay1 kb ib nc) : ib ∈ (bootH kb ib nc).tcbs := by
  have h := idT_mem P.w0 P.w0.nc0
  have e : bwv (ib.val + 0 * 8192) = ib := UScalar.eq_of_val_eq (by
    rw [show ib.val + 0 * 8192 = ib.val by omega]; exact wv (by scalar_tac))
  rwa [e] at h

/-- **`SymL` at the user boot state.** -/
theorem w1_symL (P : BootLay1 kb ib nc) : SymL bst H1 (bootCs nc) S1 := by
  have root_dn : bL.mem S1 (dnA ib) = bwv RTb := by
    have v : (dnA ib).val = ib.val + 3576 := wadd_val (by have := P.w0.ibw; have := P.w0.nc0; simp; omega)
    have h0 := P.w0.ib4k
    exact (w1S_m (a := dnA ib) (by show (dnA ib).val % 8 = 0; omega)).trans (w1M_dn0 P v)
  refine ⟨⟨fun y hy h => ?_, fun y hy h => ?_, fun c hc _ => ?_, fun y hy h => ?_⟩,
    ⟨fun c hc h => absurd (m1_scYf P hc) h, fun t ht h => absurd (m1_yield P ht) h⟩⟩
  · obtain ⟨e, v⟩ := w1_dn_cases P hy h
    rw [v, w1_root_dp P, e]
  · rcases w1T P hy with ht | rfl
    · exact absurd (w1_idle_dp P ht) h
    · rw [w1_root_dp P]; exact root_dn
  · have h' : c.val < nc := hc
    have head : bL.mem S1 (bL.nodeAt S1 c layout.node.DEBUG_TCBS) = bwv (ib.val + c.val * 8192) :=
      (w1_node P hc (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS])).trans
        (node_t P.w0 hc debug_val (Or.inr (Or.inr rfl)))
    have mem := idT_mem P.w0 h'
    rw [head]
    refine ⟨w1_idle_dp P mem, ?_⟩
    exact (w1_tI P mem (K := 3520#u64) (by simp) (fun _ => by simp)).trans
      (boot_head (r := r) (now := now) (mt := mt) P.w0 hc).2
  · obtain ⟨e, v⟩ := w1_dn_cases P hy h
    rw [v, e]
    have a0 : bL.mem S1 (affA ib) = 0#u64 := by
      have h0 := (boot_head (r := r) (now := now) (mt := mt) P.w0 (c := 0#u64)
        (show (0#u64 : U64).val < nc by simpa using P.w0.nc0)).2
      have e0 : bwv (ib.val + (0#u64 : U64).val * 8192) = ib := UScalar.eq_of_val_eq (by
        rw [show ib.val + (0#u64 : U64).val * 8192 = ib.val by simp]; exact wv (by scalar_tac))
      rw [e0] at h0
      exact (w1_tI P (w1_ib_mem P) (K := 3520#u64) (by simp) (fun _ => by simp)).trans h0
    rw [a0]
    exact (w1_tR P (K := 3520#u64) (by simp)).trans (by simp [rtW])

/-- **`SymL` at the user boot state with a kernel table.** -/
theorem w1K_symL (P : BootLay1 kb ib nc) :
    SymL bst (KtH H1 {bwv KTb}) (bootCs nc) S1 :=
  SymL.addKt (w1K_out (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) P) (w1_symL P)

end

end BootWit
end ST
end R
end W7

end Fl4ProofsA64.P1
