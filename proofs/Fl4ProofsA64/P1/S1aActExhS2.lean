import Fl4ProofsA64.P1.S1aActExhW

/-!
P1 (aarch64, Wave 31 slot 1): **the exhausted-budget entry is instantiated at `S2` with an empty budget.**

With the refill amount `sl = 0` (`S1aEntryState` at `S2` asks nothing of `sl`):
* **`s2_notSuff`**: for every arch state, `BudgetSuff` fails after `update_timestamp` (the head refill is `0`, `MIN_BUDGET > 0`).
* **`s2_exh`**: all premises of `syscall.syscall.exh.exit` hold at `S2`, so every syscall number in range ends there in
  `S1aExitState`, for every arch state.

The witness state takes budget `sl = 0`, below `MIN_BUDGET`; the kernel's configuration paths do not produce such an SC.
The witness only shows that the constructor premises hold together.

No premise. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {r mt : U64} {uw : U64 → U64}

local notation "S2" => witS r wNow mt 0#u64 uw

/-- A word of the root SC at `S2` is `rscW`'s. -/
theorem s2_scWord {K : U64} (hK : K.val < 128) :
    bL.mem S2 (core.num.U64.wrapping_add (bwv SCb) K) = rscW wNow 0#u64 K.val := by
  have v : (core.num.U64.wrapping_add (bwv SCb) K).val = SCb + K.val := by
    rw [wa_valm, vSC]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have h1 := w1_sR (kb := KB) (ib := IB) (nc := 1) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw) lay1 hK
  by_cases hal : Aligned (core.num.U64.wrapping_add (bwv SCb) K)
  swap
  · have hn : ¬ (core.num.U64.wrapping_add (bwv SCb) K).val % 8 = 0 := hal
    rw [v] at hn
    exact (BS.m_un _ hal).trans (rscW_un (by omega)).symm
  rw [witSc_m hal]
  have h1' : w1M KB IB 1 r wNow mt 0#u64 uw (core.num.U64.wrapping_add (bwv SCb) K) = rscW wNow 0#u64 K.val :=
    (w1S_m hal).symm.trans h1
  unfold witM
  repeat rw [if_neg (by rw [v]; omega)]
  exact h1'

/-- **`BudgetSuff` fails at `S2` with an empty budget** (module docstring). -/
theorem s2_notSuff (a : WA) :
    sched.update_timestamp bst AR1 S2 a ⦃ s2 a2 => ¬ BudgetSuff bst AR1 s2 a2 ⦄ := by
  obtain ⟨⟨Ac, Ub, D⟩, -, -, hC, ni, -⟩ :=
    s2_entryState (r := r) (mt := mt) (sl := 0#u64) (uw := uw) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0#u64
  have q := D.ch.blk.1.choose_spec.choose_spec
  obtain ⟨-, -, hX, -, hSg⟩ := id D.ch.blk
  have hcsc : bL.cscW S2 = bwv SCb := by
    have h := (hC ni).2.2.2.2.2.2
    have e : bL.mem S2 (scA (bL.curW S2)) = bwv SCb := by
      have v : (core.num.U64.wrapping_add (bwv RTb) 3464#u64).val = (bwv RTb).val + 3464 := by
        rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [curW2, scA_eq, wit_rtWords (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw) _ 3464
        (by norm_num) (by norm_num) v]
      simp [witRtW, rtW]
    rw [e] at h
    exact h (fun z => by have := congrArg UScalar.val z; rw [vSC] at this; simp at this)
  refine WP.spec_mono (WP.spec_and (sched.update_timestamp.w (T := (w1H KB IB 1).tcbs) Wit2.ar1_total S2 a
    (q.nodes _ q.cur)) (sched.update_timestamp.curKeep Wit2.ar1_total a D)) fun res h => ?_
  obtain ⟨s2, a2⟩ := res
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨w, k⟩ := h
  have hsc : ∀ K : U64, K.val < 128 → K.val % 8 = 0 →
      bL.mem s2 (core.num.U64.wrapping_add (bwv SCb) K) = rscW wNow 0#u64 K.val := fun K hK h8 => by
    have v : (core.num.U64.wrapping_add (bwv SCb) K).val = SCb + K.val := by
      rw [wa_valm, vSC]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have al : Aligned (core.num.U64.wrapping_add (bwv SCb) K) := by
      unfold Aligned; rw [v]; omega
    have hin : InSC (bwv SCb) ((w1H KB IB 1).scBits (bwv SCb)) (core.num.U64.wrapping_add (bwv SCb) K) := by
      rw [Heap.scBits_eq w1H_sc]; unfold InSC; rw [v, vSC]; omega
    have hO := q.omega _ (hX.1.scW _ w1_rsc _ al hin)
    have np : ¬ PPW bst S2 (core.num.U64.wrapping_add (bwv SCb) K) := fun p => by
      rcases p with e | e | e
      · have := congrArg UScalar.val e
        rw [v] at this
        revert this
        show SCb + K.val = (core.num.U64.wrapping_add KB layout.ks.WORK_UNITS).val → False
        rw [wa_valm]
        simp [layout.ks.WORK_UNITS]
        omega
      · exact out_ne_nodeA hO q.cur (q.nodes _ q.cur) (by simp [layout.node.CUR_TIME]) e
      · exact out_ne_nodeA hO q.cur (q.nodes _ q.cur) (by simp [layout.node.CONSUMED]) e
    rw [w.mem_eq al np]
    exact s2_scWord hK
  rintro ⟨sc, c, e1, -, e3⟩
  have hsc' : sc = bwv SCb := by
    have h := spec_of_eq (sched.cur_sc.spec (st := bst) s2) e1
    exact h.trans ((show bL.cscW s2 = bL.cscW S2 from k.2.2.2.1).trans hcsc)
  subst hsc'
  have hf : sporadic.sufficient bst AR1 s2 a2 (bwv SCb) c = ok false := by
    have hh : bL.mem s2 (core.num.U64.wrapping_add (bwv SCb) 80#u64) = 0#u64 := by
      rw [hsc 80#u64 (by simp) (by simp)]; rfl
    have ha : bL.mem s2 (core.num.U64.wrapping_add (bwv SCb) 104#u64) = 0#u64 := by
      rw [hsc 104#u64 (by simp) (by simp)]; rfl
    obtain ⟨mb, emb, hmb⟩ := specEx (Wit2.ar1_minBudget a2)
    have pos : 0 < mb.val := by
      have h : (0 : Fl4SpecA64.Ticks) < mb.bv := hmb ▸ Fl4SpecA64.MIN_BUDGET_pos'
      exact h
    have eaddr : core.num.U64.wrapping_add (core.num.U64.wrapping_add (bwv SCb) 96#u64)
        (core.num.U64.wrapping_mul 0#u64 16#u64) = core.num.U64.wrapping_add (bwv SCb) 96#u64 := by
      apply UScalar.eq_of_val_eq; simp [wa_valm, vSC]
    have e104 : core.num.U64.wrapping_add (core.num.U64.wrapping_add (bwv SCb) 96#u64) 8#u64 =
        core.num.U64.wrapping_add (bwv SCb) 104#u64 := by
      apply UScalar.eq_of_val_eq; simp [wa_valm, vSC]
    have rh : layout.sc.REFILL_HEAD = 80#u64 := by simp [layout.sc.REFILL_HEAD]
    have rb : layout.sc.REFILLS = 96#u64 := by simp [layout.sc.REFILLS]
    have rs : layout.sc.REFILL_SIZE = 16#u64 := by simp [layout.sc.REFILL_SIZE]
    unfold sporadic.sufficient sporadic.capacity sporadic.head sporadic.get obj.Sc.refill_head obj.Sc.r_time
      obj.Sc.r_amount obj.Sc.refill_addr
    simp only [lift, bind_ok, rh, rb, rs, LawfulStore.read_eq, hh, eaddr, e104, ha, emb]
    split
    · simp; omega
    · rename_i hc
      have e0 : c = 0#u64 := by
        apply UScalar.eq_of_val_eq
        simp at hc; simpa using hc
      subst e0
      have s0 : (0#u64 - 0#u64 : Result U64) = ok 0#u64 := by rfl
      rw [s0, bind_ok]
      simp; omega
  rw [hf] at e3
  cases ok_inj_ff e3

/-- **Every syscall number in range, with an empty budget, ends in an exit state from `S2`** (module docstring). -/
theorem s2_exh (Re bits KLv : U64 → Nat) (n : U64) (a : WA) {number : Std.I64}
    (hmm : ¬ number < fl4_abi.syscall.SYSCALL_MIN ∧ ¬ number > fl4_abi.syscall.SYSCALL_MAX) :
    syscall.syscall bst AR1 S2 a number false ⦃ _ s' _ =>
      S1aExitState bst AR1 (w1H KB IB 1) (bootCs 1) (w1OS KB IB 1) ∅ w1Ub w1Pt Set.univ w1Tb ∅ ∅ ∅ w1U w1Lv Re bits KLv n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q (s2entK r mt 0#u64 uw Re bits) s' ⦄ := by
  have E := s2_entryState (r := r) (mt := mt) (sl := 0#u64) (uw := uw) Re bits KLv n
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := id E
  have v : (core.num.U64.wrapping_add (bwv RTb) 3328#u64).val = (bwv RTb).val + 3328 := by
    rw [wa_valm, vRT]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have nvm : bL.mem S2 (stA (bL.curW S2)) ≠ sched.TS_RUNNING_VM := by
    rw [curW2, stA_eq, wit_rtWords (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw) _ 3328
      (by norm_num) (by norm_num) v]
    simp [witRtW, rtW, sched.TS_RUNNING_VM]
  refine syscall.syscall.exh.exit Wit2.ar1_total a hmm E nvm
    (syscall.prefix.ofFlags D ?_ ?_)
  · rw [curW2, s2_flags0 (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw)]
    first | simp | (apply UScalar.eq_of_val_eq; simp)
  · rw [tcb_reg_eqA]
    refine (WP.spec_ok _).2 ?_
    rw [ut_set_regA]
    refine (WP.spec_ok _).2 ?_
    have fid := wit_faultIP_id (c0 := WitMsg.copy) (r := r) (now := wNow) (mt := mt) (sl := 0#u64) (uw := uw)
    rw [fid]
    exact s2_notSuff a

end

end Fl4ProofsA64.P3.Wit
