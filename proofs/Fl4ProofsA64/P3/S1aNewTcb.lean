import Fl4ProofsA64.P3.UtRetVcpuA
import Fl4ProofsA64.P1.MdbLiveU
import Fl4ProofsA64.P3.S1aMainPin

/-!
P3 (aarch64, W36 slot 4): **`NewTcbZero`: the words a Retype of one TCB leaves zero** (`NewTcbZero`, `newTcbZero_of_win`) and the consequences the main line reads (`NewTcbZero.state`, `.prio`, `.sc`, `.aff`, `.inq`, `.capNull`, `.bound`).

The creation (`untyped.retype`, `create_object` of a TCB) initialises exactly the words at the offsets `TcbInitK` (`K < 3328 ∨ K = 3432 ∨ K = 3576 ∨ K = 3584 ∨ 3600 ≤ K`: the saved registers, the debug links and the name); **every other aligned word of the TCB is zero**:
the `STATE` word (`3328` = `TS_INACTIVE`), `FLAGS`, `MCP`/`PRIORITY`, `SC`, `YIELD_TO`, `IN_QUEUES`, the affinity (core 0) and the domain words. `NewTcbZero` adds `TcbInit0` (R1: `BOUND_VCPU`, `RUN_VCPU` and the cap-slot words `< 224` are zero).
`newTcbZero_of_win`: from `WinT st s t z 1` (the created part of a TCB window after one object, `z = 12`) and `TcbInit0 st s t`.
Premises: hypotheses only. No [S]/[J]/[W]/[V?].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST

section

variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

local notation "wa" => core.num.U64.wrapping_add

/-- **A new TCB's words** (module docstring): every word the creation does not initialise is zero, and `TcbInit0`. -/
def NewTcbZero (st : machine.Store S) [L : LawfulStore st] (s : S) (t : U64) : Prop :=
  (∀ K : U64, K.val < 4096 → K.val % 8 = 0 → ¬ TcbInitK K.val → L.mem s (wa t K) = 0#u64) ∧ TcbInit0 st s t

/-- **`NewTcbZero` from the created window** (`WinT` after one object of size `2^12`, and `TcbInit0`). -/
theorem newTcbZero_of_win {s : S} {t z : U64} (ht : TcbAddr t) (hz : z.val = 12) (hW : WinT st s t z 1) (hI : TcbInit0 st s t) :
    NewTcbZero st s t := by
  refine ⟨fun K hK h8 hn => ?_, hI⟩
  have hv : (wa t K).val = t.val + K.val := tw_val ht.fits hK
  have hal : Aligned (wa t K) := by
    have := ht.align
    unfold Aligned; rw [hv]; omega
  rcases hW (wa t K) hal (by rw [hv]; omega) (by rw [hv, hz]; omega) with h | ⟨i, hi, K', hK', e⟩
  · exact h
  · exfalso
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hv, hz] at e
    have : K' = K.val := by omega
    exact hn (this ▸ hK')

/-- The `STATE` word of a new TCB is `TS_INACTIVE` (= 0). -/
theorem NewTcbZero.state {s : S} {t : U64} (h : NewTcbZero st s t) : L.mem s (stA t) = sched.TS_INACTIVE := by
  rw [stA_eq]
  have := h.1 3328#u64 (by simp) (by simp) (by unfold TcbInitK; simp)
  rw [this]; simp [sched.TS_INACTIVE]

/-- A word at an offset `K` outside `TcbInitK` is zero (`3440`, `3448` (prio/mcp), `3464` (`SC`), `3472` (`YIELD_TO`), `3520` (affinity), `3592` (`IN_QUEUES`) …). -/
theorem NewTcbZero.word {s : S} {t : U64} (h : NewTcbZero st s t) {K : U64} (hK : K.val < 4096) (h8 : K.val % 8 = 0)
    (hn : ¬ TcbInitK K.val) : L.mem s (wa t K) = 0#u64 := h.1 K hK h8 hn

theorem u64_val_ofNat (n : Nat) (h : n < 2 ^ 64) : (⟨BitVec.ofNat 64 n⟩ : U64).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- **Both words of a cap slot `i < 7` of a new TCB are zero.** -/
theorem NewTcbZero.slot {s : S} {t i : U64} (h : NewTcbZero st s t) (ht : TcbAddr t) (hi : i.val < 7) :
    L.mem s (slotIdx t i) = 0#u64 ∧ L.mem s (wa (slotIdx t i) 8#u64) = 0#u64 := by
  have v : (slotIdx t i).val = t.val + i.val * 32 := slotIdx_val ht.fits hi
  have k0 := u64_val_ofNat (i.val * 32) (by omega)
  have k8 := u64_val_ofNat (i.val * 32 + 8) (by omega)
  have e0 : slotIdx t i = wa t ⟨BitVec.ofNat 64 (i.val * 32)⟩ := by
    apply UScalar.eq_of_val_eq
    rw [v, tw_val ht.fits (by omega)]; omega
  have e8 : wa (slotIdx t i) 8#u64 = wa t ⟨BitVec.ofNat 64 (i.val * 32 + 8)⟩ := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.wrapping_add_val_eq, v, tw_val ht.fits (by omega)]
    have := ht.fits
    simp [U64.size_def, U64.numBits]
    omega
  constructor
  · rw [e0]; exact h.2 _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · rw [e8]; exact h.2 _ (Or.inr (Or.inr ⟨by omega, by omega⟩))

end

end Fl4ProofsA64.P3
