import Fl4ProofsA64.P1.S1aActExh
import Fl4ProofsA64.P1.S1aActCloseS2

/-!
P1 (aarch64, Wave 31 slot 1): **the entry prefix as one flags-word fact, and `S2` instances of the exhausted-budget branch
facts.**

* **`syscall.prefix.ofFlags`**: the per-run prefix premise of the syscall entries follows from the flags word of the current
  thread being clear at `s` and the fact asked after `update_timestamp`.
* **`s2_noTmo`**: at `S2` the root thread's timeout-handler slot is a `Null` cap (a fact; `exh.exit` does not ask it).

The flags word at `S2` is `s2_flags0`'s; `¬ BudgetSuff` at `S2` is `s2_notSuff` (S1aActExhS2). No premise.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Uq Ub Ac Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits KLv : U64 → Nat} {n : U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {K : capability.Cap → Prop} {Ty : S → Prop}

local notation "wa" => core.num.U64.wrapping_add
local notation "CD" Ub:max s:max =>
  S1aChainD st ar H Cs OS Vc Uq Ub Pt Pp Tb Hr Te Kt Lv Re bits KLv n ia ie Ac K Ty s

/-- **The per-run prefix premise from the flags word at `s`**: writing `FAULT_IP` leaves the flags word. -/
theorem syscall.prefix.ofFlags {s : S} (D : CD Ub s) {P : S → Prop}
    (hf : (L.mem s (wa (L.curW s) 3456#u64) &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64)
    (h : obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 => P s1 ⦄ ⦄) :
    obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP ⦃ next =>
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub next 4#u64) ⦃ s1 =>
        obj.Tcb.flags st (L.curW s) s1 ⦃ f => (f &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS) = 0#u64 ∧ P s1 ⦄ ⦄ ⦄ := by
  have q := D.ch.blk.1.choose_spec.choose_spec
  have ht := q.tcbs _ q.curT
  refine WP.spec_mono h fun next hn => ?_
  refine WP.spec_mono (WP.spec_and (obj.Tcb.set_reg.wrK s _ layout.reg.FAULT_IP _ ht (by simp [layout.reg.FAULT_IP]))
    hn) ?_
  rintro s1 ⟨⟨K, hK, e⟩, hP⟩
  have hKb : K.val < 3328 := by
    have : layout.reg.FAULT_IP.val < 384 := by simp [layout.reg.FAULT_IP]
    omega
  rw [flags_ok]
  refine (WP.spec_ok _).2 ⟨?_, hP⟩
  rw [e]
  refine (congrArg (fun v : U64 => v &&& fl4_abi.consts.tcb_flag.TRAP_SYSCALLS)
    (L.mem_wr_ne (field_aligned ht (by omega) (by omega)) (field_aligned (K := 3456#u64) ht (by simp) (by simp))
      (fun e' => field_ne (K1 := K) (K2 := 3456#u64) ht ht (by omega) (by simp)
        (fun _ k => by rw [k] at hKb; simp at hKb) (UScalar.eq_of_val_eq e')))).trans hf

end Fl4ProofsA64.P1.W7.R.ST

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

variable {r mt sl : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt sl uw

/-- **The root thread has no timeout handler at `S2`** (module docstring). -/
theorem s2_noTmo : ∀ p b x y g gr,
    capA bst S2 (slotIdx (bL.curW S2) layout.tcb.SLOT_TIMEOUT_HANDLER) ≠ .Endpoint p b x y g gr := by
  intro p b x y g gr h
  rw [curW2] at h
  have v : (slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER).val = (bwv RTb).val + 128 := by
    have e : slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER = core.num.U64.wrapping_add (bwv RTb) 128#u64 := by
      unfold slotIdx; congr 1
      apply UScalar.eq_of_val_eq; simp [layout.tcb.SLOT_TIMEOUT_HANDLER]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [e, wa_valm, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have v8 : (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER) 8#u64).val
      = (bwv RTb).val + 136 := by
    rw [wa_valm, v, vRT]; exact Nat.mod_eq_of_lt (by simp)
  have m0 : bL.mem S2 (slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER) = 0#u64 := by
    rw [wit_rtWords (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 128
      (by norm_num) (by norm_num) v]
    simp [witRtW, rtW]
  have m8 : bL.mem S2 (core.num.U64.wrapping_add (slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER) 8#u64) = 0#u64 := by
    rw [wit_rtWords (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) _ 136
      (by norm_num) (by norm_num) v8]
    simp [witRtW, rtW]
  have e := capA_eq (st := bst) S2 (slotIdx (bwv RTb) layout.tcb.SLOT_TIMEOUT_HANDLER)
  rw [DPF.slot_cap_dec, m0, m8, decode_zero] at e
  rw [← okinj e] at h
  cases h

end

end Fl4ProofsA64.P3.Wit
