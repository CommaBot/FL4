import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aMainRun5

/-!
P3 (aarch64, W36 slot 4): **the words `Main8` takes from the exit of step 3, carried over steps 4 and 5** (`keep45_c8`).

`C8W` is the two cap words and the `NEXT` word of root slot 53, the two cap words of root slot 1002, and the two cap words of the
new TCB's slot 2. None of them is in `W45`: the user steps and `TCBSetSchedParams` write no `OS` slot (`U`, `V`), and
`TCBConfigure` writes other slot, TCB and node words (`Cfg5W`, by the addresses of the boot parameters).
Premises: hypotheses only. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "IP" => (bwv IPb)

/-- The words `Main8` reads at `y3` that `MainInv` does not state (module docstring), as numbers. -/
def C8W (b : U64) : Prop :=
  b.val = RRb + 32 * 53 ∨ b.val = RRb + 32 * 53 + 8 ∨ b.val = RRb + 32 * 53 + 24 ∨ b.val = RRb + 32 * 1002 ∨
  b.val = RRb + 32 * 1002 + 8 ∨ b.val = UTb + 4096 + 64 ∨ b.val = UTb + 4096 + 72

/-- The six words of `InsFoot` as numbers. -/
theorem insFoot_vals {D src nx b : U64} {d s n : Nat} (hd : D.val = d) (hs : src.val = s) (hn : nx.val = n)
    (bd : d + 32 < 2 ^ 64) (bs : s + 32 < 2 ^ 64) (bn : n + 32 < 2 ^ 64) (h : Fl4ProofsA64.P1.W7.R.ST.InsFoot D src nx b) :
    b.val = d ∨ b.val = d + 8 ∨ b.val = d + 16 ∨ b.val = d + 24 ∨ b.val = s + 24 ∨ b.val = n + 16 := by
  have e8 : (8#u64 : U64).val = 8 := by simp
  have e16 : (16#u64 : U64).val = 16 := by simp
  have e24 : (24#u64 : U64).val = 24 := by simp
  unfold Fl4ProofsA64.P1.W7.R.ST.InsFoot at h
  rcases h with h | h | h | h | h | ⟨-, h⟩
  · exact Or.inl (by rw [h, hd])
  · exact Or.inr (Or.inl (by rw [h, waV (by rw [hd, e8]; omega), hd, e8]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h, waV (by rw [hd, e16]; omega), hd, e16])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, waV (by rw [hd, e24]; omega), hd, e24]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, waV (by rw [hs, e24]; omega), hs, e24])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h, waV (by rw [hn, e16]; omega), hn, e16])))))

variable {sl : U64}

/-- **Steps 4 and 5 keep the `C8W` words** (module docstring). -/
theorem keep45_c8 {OS : Set U64} {y3 y5 : BS} (w : WritesIn bst y3 y5 (W45 sl y3))
    (hk3 : bL.ksb y3 = KB) (hc3 : bL.cpu y3 = 0#u64)
    (U : ∀ b, UsrAW (bl4 IP) (rl4 255#u64) RT b ∨ UsrAW (bl5 IP) rl5 RT b → ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32))
    (V : ∀ b, SspW (rcPre (usrS4 RT y3 (bl4 IP) (rl4 255#u64)) RT) RT TT (mainBootP TT sl).sc 255#u64 b →
      ∀ z ∈ OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32))
    (m53 : bwv (RRb + 32 * 53) ∈ OS) (m1002 : bwv (RRb + 32 * 1002) ∈ OS) (mT : bwv (UTb + 4096 + 64) ∈ OS) :
    KeepW bst y3 y5 C8W := by
  refine KeepW.of_writes w fun b _ hb hw => ?_
  have v53 : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by norm_num)
  have v1002 : (bwv (RRb + 32 * 1002)).val = RRb + 32 * 1002 := bwv_val (by norm_num)
  have vT2 : (bwv (UTb + 4096 + 64)).val = UTb + 4096 + 64 := bwv_val (by norm_num)
  have inOS : ∃ z ∈ OS, z.val ≤ b.val ∧ b.val < z.val + 32 := by
    rcases hb with h | h | h | h | h | h | h
    · exact ⟨_, m53, by rw [v53]; omega⟩
    · exact ⟨_, m53, by rw [v53]; omega⟩
    · exact ⟨_, m53, by rw [v53]; omega⟩
    · exact ⟨_, m1002, by rw [v1002]; omega⟩
    · exact ⟨_, m1002, by rw [v1002]; omega⟩
    · exact ⟨_, mT, by rw [vT2]; omega⟩
    · exact ⟨_, mT, by rw [vT2]; omega⟩
  obtain ⟨z, hz, h1⟩ := inOS
  unfold W45 at hw
  rcases hw with (h | h) | (h | h)
  · exact U b (Or.inl h) z hz h1
  · exact V b h z hz h1
  · exact U b (Or.inr h) z hz h1
  have hcn : (mainBootP TT sl).cn = bwv RRb := rfl
  have hr : (mainBootP TT sl).r = RT := rfl
  have ht : (mainBootP TT sl).t = TT := rfl
  have vt : (TT).val = UTb + 4096 := bwv_val (by norm_num)
  have vr : (RT).val = RTb := vRT
  have vc : (bwv RRb).val = RRb := vRR
  unfold Cfg5W at h
  rw [hcn, hr, ht] at h
  have s0 : (slotIdx TT layout.tcb.SLOT_CTABLE).val = UTb + 4096 := by
    have e : layout.tcb.SLOT_CTABLE.val = 0 := by simp [layout.tcb.SLOT_CTABLE]
    rw [slotIdx_val (by rw [vt, e]; norm_num) (by rw [e]; omega), vt, e]
  have s1 : (slotIdx TT layout.tcb.SLOT_VTABLE).val = UTb + 4096 + 32 := by
    have e : layout.tcb.SLOT_VTABLE.val = 1 := by simp [layout.tcb.SLOT_VTABLE]
    rw [slotIdx_val (by rw [vt, e]; norm_num) (by rw [e]; omega), vt, e]
  have e2 : (2#u64 : U64).val = 2 := by simp
  have e3 : (3#u64 : U64).val = 3 := by simp
  have c2 : (mainSlot (bwv RRb) 2#u64).val = RRb + 64 := by
    rw [mainSlot_val (by rw [vc, e2]; norm_num) (by rw [e2]; omega), vc, e2]
  have c3 : (mainSlot (bwv RRb) 3#u64).val = RRb + 96 := by
    rw [mainSlot_val (by rw [vc, e3]; norm_num) (by rw [e3]; omega), vc, e3]
  have add : ∀ (u K : U64), u.val + K.val < 2 ^ 64 → (wa u K).val = u.val + K.val := fun u K h => waV h
  have hb' := hb
  unfold C8W at hb'
  have apart : (RTb + 4096 ≤ RRb ∨ RRb + 2 ^ 18 ≤ RTb) ∧ (UTb + 2 ^ 20 ≤ RRb ∨ RRb + 2 ^ 18 ≤ UTb) ∧
      (UTb + 2 ^ 20 ≤ RTb ∨ RTb + 4096 ≤ UTb) := by norm_num
  have apart2 : (IBn + 4096 ≤ RRb ∨ RRb + 2 ^ 18 ≤ IBn) ∧ (IBn + 4096 ≤ UTb ∨ UTb + 2 ^ 20 ≤ IBn) := by norm_num
  rcases h with (h | (h | h) | h) | h
  · have := congrArg UScalar.val h
    rw [vStA (show TcbAddr RT from rtAddr), vr] at this
    omega
  · have := insFoot_vals (d := UTb + 4096) (s := RRb + 64) (n := RTb) s0 c2 vr (by norm_num) (by norm_num) (by norm_num) h
    omega
  · have vr32 : (wa RT 32#u64).val = RTb + 32 := by
      have e32 : (32#u64 : U64).val = 32 := by simp
      rw [add _ _ (by rw [vr, e32]; norm_num), vr, e32]
    have := insFoot_vals (d := UTb + 4096 + 32) (s := RRb + 96) (n := RTb + 32) s1 c3 vr32 (by norm_num) (by norm_num) (by norm_num) h
    omega
  · have e := congrArg UScalar.val h
    rw [add _ _ (by rw [vt]; simp), vt] at e
    simp at e
    omega
  · have kbn : RRb + 2 ^ 18 ≤ KBn ∨ KBn + 2 ^ 20 ≤ RRb := by norm_num
    have kbt : UTb + 2 ^ 20 ≤ KBn ∨ KBn + 2 ^ 20 ≤ UTb := by norm_num
    have node : ∀ o : U64, o.val < 4288 → b = bL.nodeA y3 o → False := fun o ho e => by
      have v := congrArg UScalar.val e
      rw [nodeA_valKB hk3 hc3 ho] at v
      omega
    unfold SchedResW at h
    rcases h with h | h | h | h | h <;>
      exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
        layout.node.IPI_PENDING_HI]) h

end

end Fl4ProofsA64.P3.Wit
