import Fl4ProofsA64.P3.S1aMainSeg6
import Fl4ProofsA64.P3.S1aMainOsApart
import Fl4ProofsA64.P3.S1aMainUsr

/-!
P3 (aarch64, W36 slot 5): **the user step of step 6 (`Usr6`) and the slots after the TCB Retype**.
* `s1aRtSlots_sub`, `s1aRtSlots_tcb`: the slots after retyping one TCB at `t` are the old ones and slots of `[t, t + 4096)`;
* `usr6_of`: `Usr6` from the IPC page object, the root thread's slot 2 cap, `HeapOK` and `SlotPlaced`.
Premises: hypotheses only. No [P]/[S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)

theorem s1aRtSlots_sub (OS : Set U64) (t : U64) : OS ⊆ s1aRtSlots OS false 1#u64 0#u64 t 1#u64 :=
  Set.subset_union_left

theorem s1aRtSlots_tcb {OS : Set U64} {t : U64} :
    ∀ z ∈ s1aRtSlots OS false 1#u64 0#u64 t 1#u64, z ∈ OS ∨ (t.val ≤ z.val ∧ z.val + 32 ≤ t.val + 4096) := by
  rintro z (hz | ⟨-, j, hj, i, hi, e⟩)
  · exact Or.inl hz
  · right
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hj0 : j = 0 := by omega
    have hi7 : i < 7 := by
      rcases hi with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    have eb : (bjA t (zA (1#u64 : U64).val 0#u64) 0).val = t.val := by
      have hb : t.val < 2 ^ 64 := by
        have := t.hBounds
        simpa [UScalarTy.U64_numBits_eq] using this
      rw [bjA_val (by rw [Nat.zero_mul, Nat.add_zero]; exact hb), Nat.zero_mul, Nat.add_zero]
    rw [hj0, eb] at e
    omega

theorem usr6_of {g1 : S1aG BS} {p : MainP} {y : BS} {ip sp : U64} (hok : HeapOK g1.H) (hsp : SlotPlaced g1.H g1.OS)
    (hr : g1.H p.r = some .tcb) (hT : TcbAddr p.r) (hH : g1.H (bwv IPb) = some (.other 12))
    (hsl : slotIdx RT 2#u64 ∈ g1.OS)
    (hc : capA bst y (slotIdx RT 2#u64) = .Frame (bwv IPb) .Small 3#u64 false false false 0#u64 0#u64) :
    Usr6 g1 p y ip sp := by
  refine { page := ?_, os := ?_ }
  · refine ⟨⟨bwv IPb, slotIdx RT 2#u64, .Small, 3#u64, false, false, 0#u64, 0#u64, 12#u64, hH, hsl, hc, rfl, by simp, ?_⟩⟩
    intro q hq
    exact absurd hq List.not_mem_nil
  · intro b hb
    have key : p.r.val + 224 ≤ b.val ∧ b.val < p.r.val + 4096 := by
      rcases hb with ⟨q, hq, -⟩ | ⟨q, hq, e⟩ | e
      · exact absurd hq List.not_mem_nil
      · have h37 := rl6_lt ip sp q hq
        have := Endp.regA_val hT (i := q.1) h37
        have := congrArg UScalar.val e
        omega
      · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        have := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
        have := congrArg UScalar.val e
        omega
    exact os_apart_tcb hok hsp hr key.1 key.2

end

end Fl4ProofsA64.P3.Wit
