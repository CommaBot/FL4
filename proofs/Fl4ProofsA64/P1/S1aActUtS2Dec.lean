import Fl4ProofsA64.P1.S1aActUtS2Own
import Fl4ProofsA64.P1.S1aActUtS2
import Fl4ProofsA64.P1.S1aActUtGrowRun

/-!
P1 (aarch64, Wave 32 slot 4, S2 instance 1): **the premises of `untyped.decode.growChain` at the Retype state** (`ut_growChain`).

At `witSuN mn mu r wNow mt sl uw` (the root task's `Untyped_Retype` of the RAM Untyped, cap register `53`) every hypothesis of `untyped.decode.growChain` is discharged:
the chain `D0` (`s2_s1aChainD`), `DecPre` / `SysPlace` (`ut_decPre`, `ut_sysPlace`), the source cap (`wit_capU`), `A64FrameMasks` (`wit_frameMasksU`),
`PoolNamed` (the ASID table is `w1`'s: `w1_column`), `hal` (`Ub' ⊆ w1Ub`), `SlotPlaced` (`w1_slotPlaced`), `hresT` (`ut_hresT`), `hresV` (no VCPU), `hown` (`ut_hown`),
and the kernel-table fact `KTab witArA ∅` (the model arch's TTBR1 entries are `0`).

**The arch is `witArA`, not `AR1`.** `AR1 = w1Ar witArA` has the kernel table descriptor `L0[256]`, so `KTab AR1 ∅` is false, while the chain at `S2` has `Kt = ∅` (the heap `w1H` has no kernel-table object).
`untyped.decode.growChain` needs `KTab ar Kt KLv`, so it applies at `witArA` (no kernel table) and not at `AR1`: the decode here runs over `witArA`, which differs from `AR1` only in `kernel_ttbr1_entry`.
A Retype witness at `AR1` itself needs the `KtH` world (`Kt = {KTb}`).

**This is a conditional statement.** It says: *if* the decode creates an Endpoint or a Notification (`nt = 2 ∨ 3`) without a reset, the chain with `DelIn` holds at the grown heap; otherwise it says nothing
(`nt` is not pinned to the registers — `UtArgs` abstracts the register reads — and no claim is made that an object is created). It is **not** a closed witness of a Retype.
Premises: none beyond `s2_s1aChainD`'s. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "H1" => w1H KB IB 1

variable {mn mu r mt sl : U64} {uw : U64 → U64}

/-- **Every slot of `w1OS` reads the same cap at the Retype state as at `w1`**: its two words lie off the current core's node. -/
theorem ut_osKeep {y : U64} (hy : y ∈ w1OS KB IB 1) :
    capA bst (witSuN mn mu r wNow mt sl uw) y = capA bst (w1S KB IB 1 r wNow mt sl uw) y := by
  have hk := kbv
  have hi := ibv
  have loc : y.val + 40 ≤ KBn + 223488 ∨ (KBn + 223520 ≤ y.val ∧ y.val + 40 ≤ RTb + 256) := by
    rcases w1OS_val lay1 hy with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩
    · right; have := ibv; omega
    · right; omega
    · right; omega
    · left; omega
  have v8 : (wa y 8#u64).val = y.val + 8 := wadd_val (by simp; omega)
  have e0 : bL.mem (witSuN mn mu r wNow mt sl uw) y = bL.mem (w1S KB IB 1 r wNow mt sl uw) y :=
    ks_keep (c0 := WitMsg.retypeN mn mu) (by omega)
  have e8 : bL.mem (witSuN mn mu r wNow mt sl uw) (wa y 8#u64) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa y 8#u64) :=
    ks_keep (c0 := WitMsg.retypeN mn mu) (by rw [v8]; omega)
  unfold capA
  rw [e0, e8]

/-- **`PoolNamed` at the Retype state**: the ASID table words and the slots' caps are `w1`'s. -/
theorem ut_poolNamed : PoolNamed bst (w1OS KB IB 1) (witSuN mn mu r wNow mt sl uw) := by
  obtain ⟨⟨-, -, hpn, -⟩, -⟩ := w1_column (kb := KB) (ib := IB) (nc := 1) (r := r) (now := wNow) (mt := mt) (sl := sl)
    (uw := uw) lay1 Set.univ
  intro i
  have hk := kbv
  have hA := AtOff.v i
  have v : (wa KB (AtOff i)).val = (KB : U64).val + (AtOff i).val := wadd_val (by omega)
  have hb : bL.mem (witSuN mn mu r wNow mt sl uw) (wa KB (AtOff i)) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa KB (AtOff i)) :=
    ks_keep (c0 := WitMsg.retypeN mn mu) (Or.inr (Or.inl ⟨by rw [v]; omega, by rw [v]; omega⟩))
  have e : vspace.asid_table bst (witSuN mn mu r wNow mt sl uw) i = vspace.asid_table bst (w1S KB IB 1 r wNow mt sl uw) i := by
    rw [vspace.asid_table.eq, vspace.asid_table.eq]
    show ok (bL.mem (witSuN mn mu r wNow mt sl uw) (wa KB (AtOff i))) = ok (bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa KB (AtOff i)))
    rw [hb]
  rw [e]
  refine WP.spec_mono (hpn i) fun pool hp hne => ?_
  obtain ⟨y, hy, b, hc⟩ := hp hne
  exact ⟨y, hy, b, by rw [ut_osKeep hy]; exact hc⟩

/-- **`ArchTotal` of the model arch without a kernel table.** -/
theorem ut_total : P0.ArchTotal Wit2.witArA := by
  constructor <;> intros <;> exact (WP.spec_ok _).2 trivial

theorem ut_plat : ArchPlat Wit2.witArA := ⟨⟨40#u64, fun _ => rfl⟩, fun _ => rfl⟩

/-- **`KTab witArA ∅`**: the arch without a kernel TTBR1 table has `0` for every kernel level-0 entry.
(`AR1` itself has the table descriptor `L0[256]`, so `KTab AR1 ∅` is false.) -/
theorem ut_ktab (KLv : U64 → Nat) : KTab Wit2.witArA (∅ : Set U64) KLv :=
  KTab.empty KLv fun a i e _ he => by
    have he' : (ok 0#u64 : Result U64) = ok e := he
    have : (0#u64 : U64) = e := ok_inj_ff he'
    subst this
    decide

set_option maxHeartbeats 16000000 in
/-- **The chain over the grown heap after an Endpoint / Notification retype, at the Retype state** (module docstring; conditional). -/
theorem ut_growChain (Re bits KLv : U64 → Nat) (n : U64) (a : Wit2.WA) (lbl len buf : U64) :
    ∃ Ub', Ub' ⊆ w1Ub ∧
      untyped.decode bst Wit2.witArA (witSuN mn mu r wNow mt sl uw) a lbl len (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) buf witExtra ⦃ _ q _ =>
        ∃ (H' : Heap) (OS' : Set U64),
          (∃ (H1' : Heap) (OS1 : Set U64) (s1 : BS) (lo hi : Nat) (aligned nt us dest off win : U64),
              S1aRtIn bst (H1) (bootCs 1) (w1OS KB IB 1) w1U (H1).scs (witSuN mn mu r wNow mt sl uw)
                (IB : U64).val ((IB : U64).val + 1 * 8192) (bwv (RRb + 32 * 53)) (bwv UTb) 20#u64 0#u64 false witExtra
                H1' H' OS1 s1 q lo hi aligned nt us dest off win ∧
              OS' = s1aRtSlots OS1 false nt us aligned win ∧
              ((nt.val = 2 ∨ nt.val = 3) → H1' = H1 →
                ∃ (Hr' Ac' : Set U64), S1aChainD bst Wit2.witArA H' (bootCs 1) OS' ∅ w1Ub Ub' w1Pt Set.univ w1Tb Hr' ∅ ∅ w1Lv Re bits KLv n
                  (IB : U64).val ((IB : U64).val + 1 * 8192) Ac' S2Q (s2entK r mt sl uw Re bits) q)) ∨
          (H' = H1 ∧ OS' = w1OS KB IB 1 ∧ q = witSuN mn mu r wNow mt sl uw) ⦄ := by
  obtain ⟨Ub', hUb, D0⟩ := s2_s1aChainD (c0 := WitMsg.retypeN mn mu) (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw)
    ut_total ut_plat Re bits KLv n
  refine ⟨Ub', hUb, ?_⟩
  exact untyped.decode.growChain ut_total (ut_ktab KLv) (Ac0 := (H1).scs) D0 ut_decPre ut_sysPlace
    ((capA_eq _ _).trans (congrArg ok wit_capU)) rfl ut_poolNamed (fun b hb => (hUb hb).1)
    (w1_slotPlaced lay1) (fun _ _ => ut_hresT) (fun _ _ v hv => hv.elim) ut_hown a lbl len buf

end

end Fl4ProofsA64.P3.Wit
