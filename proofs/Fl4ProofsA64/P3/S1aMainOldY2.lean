import Fl4ProofsA64.P3.S1aCfgTwo2
import Fl4ProofsA64.P3.S1aMainOldBoot
import Fl4ProofsA64.P3.S1aMainW3Apart

/-!
P3 (aarch64, W36 slot 4): **`mainOld_y2`, the second half: the boot words `MainOld` pins reach the exit `y2` of the two-step run unchanged** (`Pin2`: the pinned words but the new SchedContext's and root slot `1000`'s).

Four hops carry a word from the boot state `S1` to `y2`: the witness's message words (`WitW`), step 1's write set (`ScW SU`), the second user step (`AW`, `cfgS4`) and step 2's write set (`Wr`). All four are explicit and every address is a boot literal, so *write set ∩ `Pin2` = ∅* is arithmetic:
`Y2W` is the union of the four write sets as numbers; `y2W_apart : Y2W v → ¬ Pin2 v` (one `omega`); `wr_num` / `scw_num` / `witW_num` / `aw_num` put each write set into `Y2W`.
Premises: the arch facts of the two intermediate states (`ksb = KB`, `cpu = 0`) and `NEXT(slot 53) = 0` at the witness (boot: the Untyped has no CDT successor). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)

/-- **The words of `MainOld` the boot state fixes and the two steps keep** (as numbers): the root SC's window, three root-TCB words, the idle TCB's `MCP`, root slots `0 1 2 3` (cap words) and the CDT successor words of slots 2, 3, four node words and the two kernel-state words. -/
def Pin2 (v : Nat) : Prop :=
  (SCb ≤ v ∧ v < SCb + 128) ∨ v = RTb + 3440 ∨ v = RTb + 3448 ∨ v = RTb + 3520 ∨ v = IBn + 3440 ∨
  v = RRb ∨ v = RRb + 8 ∨ v = RRb + 32 ∨ v = RRb + 40 ∨ v = RRb + 64 ∨ v = RRb + 72 ∨ v = RRb + 96 ∨ v = RRb + 104 ∨
  v = RRb + 88 ∨ v = RRb + 120 ∨
  v = KBn + 223488 + 40 ∨ v = KBn + 223488 + 48 ∨ v = KBn + 223488 + 32 ∨ v = KBn + 223488 + 4256 ∨
  v = KBn + 16 ∨ v = KBn + 8

/-- **The four write sets as numbers.** -/
def Y2W (v : Nat) : Prop :=
  v = KBn + 223488 ∨ v = KBn + 223488 + 16 ∨ v = KBn + 223488 + 24 ∨ (RTb + 256 ≤ v ∧ v < RTb + 552) ∨
  v = RTb + 3328 ∨ v = RTb + 3584 ∨ v = IBn + 3584 ∨
  v = KBn + 223488 + 80 ∨ v = KBn + 223488 + 56 ∨ v = KBn + 223488 + 120 ∨ v = KBn + 223488 + 128 ∨ v = KBn + 223488 + 88 ∨
  v = RRb + 1696 ∨ v = RRb + 1704 ∨ v = RRb + 1720 ∨
  v = RRb + 32000 ∨ v = RRb + 32008 ∨ v = RRb + 32016 ∨ v = RRb + 32024 ∨
  (UTb ≤ v ∧ v < UTb + 128) ∨ v = IPb + 976 ∨ v = IPb + 40

theorem y2W_apart {v : Nat} (h : Y2W v) : ¬ Pin2 v := by
  intro hp
  unfold Y2W at h
  unfold Pin2 at hp
  omega

theorem tcbRT : TcbAddr RT := tcbAddr_lit vRT (by norm_num) (by norm_num) (by norm_num)

/-- A node word of a state with kernel base `KB` and core `0`. -/
theorem nodeA_valKB {s : BS} (hk : bL.ksb s = KB) (hc : bL.cpu s = 0#u64) {o : U64} (ho : o.val < 4288) :
    (bL.nodeA s o).val = KBn + 223488 + o.val := by
  have hf : (bL.ksb s).val + ksSizeA ≤ 2 ^ 64 := by rw [hk, kbv]; unfold ksSizeA; norm_num
  have hc' : (bL.cpu s).val < 128 := by rw [hc]; simp
  unfold LawfulStore.nodeA
  rw [Fl4ProofsA64.P3.Sched.nodeAt_valSc hf hc' ho, hk, hc, kbv]; simp

/-- **`SchedResW` as numbers.** -/
theorem sched_num {s : BS} (hk : bL.ksb s = KB) (hc : bL.cpu s = 0#u64) {b : U64} (h : SchedResW s b) : Y2W b.val := by
  have a1 := nodeA_valKB hk hc (o := layout.node.SCHED_ACTION) (by simp)
  have a2 := nodeA_valKB hk hc (o := layout.node.ARMED) (by simp)
  have a3 := nodeA_valKB hk hc (o := layout.node.REPROGRAM) (by simp)
  have a4 := nodeA_valKB hk hc (o := layout.node.IPI_PENDING) (by simp)
  have a5 := nodeA_valKB hk hc (o := layout.node.IPI_PENDING_HI) (by simp)
  simp at a1 a2 a3 a4 a5
  unfold SchedResW at h
  unfold Y2W
  rcases h with h | h | h | h | h <;> rw [h] <;> omega

/-- **The witness's message words as numbers.** -/
theorem witW_num {b : U64} (h : WitW b) : Y2W b.val := by
  unfold WitW at h
  unfold Y2W
  omega

/-- **The second user step's words as numbers.** -/
theorem aw_num {b : U64} (h : AW b) : Y2W b.val := by
  unfold Y2W
  rcases h with rfl | rfl | ⟨x, hx, rfl⟩
  · rw [vUW1]; omega
  · rw [vUW5]; omega
  · have := Endp.regA_val tcbRT (i := x) hx
    rw [this, vRT]; omega

/-- **Step 2's write set as numbers.** -/
theorem wr_num {s : BS} (hk : bL.ksb s = KB) (hc : bL.cpu s = 0#u64) {b : U64}
    (h : (¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨ SchedResW s b) : Y2W b.val := by
  rcases h with (h | h) | h
  · unfold Outside at h
    rw [vUT] at h
    unfold Y2W
    norm_num at h
    omega
  · unfold Y2W; rw [h, vStA tcbRT, vRT]; omega
  · exact sched_num hk hc h


theorem ktH_tcb {H : Heap} {Kt : Set U64} {u : U64} (h : KtH H Kt u = some .tcb) : H u = some .tcb := by
  unfold KtH Heap.add at h
  by_cases hn : u ∈ Kt
  · simp [hn] at h
  · simpa [hn] using h

/-- **Step 1's write set as numbers**; the source's old successor is null on the witness (`hnx`). -/
theorem scw_num {s : BS} (hk : bL.ksb s = KB) (hc : bL.cpu s = 0#u64)
    (hnx : nxA bst (bL.wr s (stA RT) sched.TS_RESTART) (bwv (RRb + 32 * 53)) = 0#u64) {b : U64} (h : ScW s b) :
    Y2W b.val := by
  unfold ScW at h
  have vs53 : (bwv (RRb + 32 * 53)).val = RRb + 32 * 53 := bwv_val (by norm_num)
  rcases h with h | h | h
  · unfold Y2W; rw [h, vStA tcbRT, vRT]; omega
  · exact sched_num hk hc h
  · rcases h with h | h | h | ⟨h0, h⟩ | ⟨i, hi, h⟩ | ⟨-, h1, h2⟩ | h | ⟨u, hu, h⟩
    · unfold Y2W; rw [h, vs53]; omega
    · unfold Y2W; rw [h, waL _ _ 8 (by simp) (by rw [vs53]; norm_num), vs53]; omega
    · unfold Y2W; rw [h, waL _ _ 24 (by simp) (by rw [vs53]; norm_num), vs53]; omega
    · exact absurd hnx h0
    · have : i = 0 := by omega
      subst this
      have hi0 : wa 1000#u64 ⟨BitVec.ofNat 64 0⟩ = 1000#u64 := by
        first | rfl | decide
      have dv : (djA (bwv RRb) 1000#u64 0).val = RRb + 32000 := by
        show (slotIdx (bwv RRb) (wa 1000#u64 ⟨BitVec.ofNat 64 0⟩)).val = _
        rw [hi0, slotIdx_val (by rw [vRR]; norm_num) (by simp), vRR]; simp
      unfold Y2W
      rcases h with h | h | h | h
      · rw [h, dv]; omega
      · rw [h, waL _ _ 8 (by simp) (by rw [dv]; norm_num), dv]; omega
      · rw [h, waL _ _ 16 (by simp) (by rw [dv]; norm_num), dv]; omega
      · rw [h, waL _ _ 24 (by simp) (by rw [dv]; norm_num), dv]; omega
    · unfold Y2W
      rw [vUT] at h1 h2
      simp at h2
      omega
    · have hkw : bL.ksb (bL.wr s (stA RT) sched.TS_RESTART) = KB := (LawfulStore.ksb_wr ..).trans hk
      have hf : (bL.ksb (bL.wr s (stA RT) sched.TS_RESTART)).val + ksSizeA ≤ 2 ^ 64 := by
        rw [hkw, kbv]; unfold ksSizeA; norm_num
      have hv : b.val = KBn + 223488 + 88 := by
        rw [h]; unfold nwA
        rw [Fl4ProofsA64.P3.Sched.nodeAt_valSc hf (by simp) (by simp), hkw, kbv]; simp
      unfold Y2W; omega
    · have hw : (w1H KB IB 1) u = some .tcb := ktH_tcb hu
      have hu2 : u ∈ (w1H KB IB 1).tcbs := hw
      have hib := ibv
      unfold Y2W
      rcases w1H_tcbs lay1 hu2 with ⟨c, hc1, e⟩ | e
      · have c0 : c = 0 := by omega
        subst c0
        have e' : u.val = IBn := by rw [e, hib]
        rw [h, dpA_val' (by rw [e']; norm_num), e']; omega
      · rw [h, dpA_val' (by rw [e]; norm_num), e]; omega

section hops
variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw
local notation "S1" => w1S KB IB 1 r wNow mt sl uw

/-- **The witness's message words are the only difference between the boot state and `SU`.** -/
theorem hop0 {b : U64} (hb : Aligned b) (h : ¬ WitW b) : bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) b = bL.mem (w1S KB IB 1 r wNow mt sl uw) b := by
  show (BS.of (witM (WitMsg.retypeN 5#u64 7#u64) (w1M KB IB 1 r wNow mt sl uw)) KB 0#u64).m b =
    (BS.of (w1M KB IB 1 r wNow mt sl uw) KB 0#u64).m b
  rw [BS.of_m _ _ _ hb, BS.of_m _ _ _ hb]
  exact witM_keep h

/-- **On the witness the Untyped's CDT successor is null** (the root-CNode slot `53`'s `NEXT` word decodes to `0`). -/
theorem nx53_boot : nxA bst (bL.wr (witSuN 5#u64 7#u64 r wNow mt sl uw) (stA RT) sched.TS_RESTART) (bwv (RRb + 32 * 53)) = 0#u64 := by
  have v53 : (wa (rs 53) 24#u64).val = RRb + 32 * 53 + 24 := by
    rw [waL _ _ 24 (by simp) (by rw [rs_val (by norm_num)]; norm_num), rs_val (by norm_num)]
  have al53 : Aligned (wa (rs 53) 24#u64) := by unfold Aligned; omega
  have alst : Aligned (stA RT) := by
    unfold Aligned; rw [vStA tcbRT, vRT]
  have hw : bL.mem (bL.wr (witSuN 5#u64 7#u64 r wNow mt sl uw) (stA RT) sched.TS_RESTART) (wa (rs 53) 24#u64) =
      bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) (wa (rs 53) 24#u64) :=
    bL.mem_wr_ne alst al53 (by
      intro e
      rw [vStA tcbRT, vRT, v53] at e
      omega)
  have h0 : bL.mem (witSuN 5#u64 7#u64 r wNow mt sl uw) (wa (rs 53) 24#u64) = bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa (rs 53) 24#u64) :=
    hop0 al53 (by
      intro h
      unfold WitW at h
      rw [v53] at h
      omega)
  have h1 : bL.mem (w1S KB IB 1 r wNow mt sl uw) (wa (rs 53) 24#u64) = mdbR 1 53 24 :=
    rs_md (r := r) (now := wNow) (mt := mt) (sl := sl) (uw := uw) lay1 (i := 53) (by norm_num) (K := 24#u64) (k := 24) rfl (by omega) (by omega)
  show sxF (bL.mem _ (wa (rs 53) 24#u64)) = 0#u64
  rw [hw, h0, h1]
  unfold mdbR
  split_ifs <;> first | decide | omega

/-- **Every pinned word keeps its boot value up to `y2`** (the four hops). -/
theorem y2_keep {s' y2 : BS} (hk1 : bL.ksb s' = KB) (hc1 : bL.cpu s' = 0#u64)
    (hW1 : WritesIn bst (witSuN 5#u64 7#u64 r wNow mt sl uw) s' (ScW (witSuN 5#u64 7#u64 r wNow mt sl uw)))
    (hW2 : WritesIn bst (rcPre (cfgS4 20#u64 s') RT) y2 (fun b => (¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨
      SchedResW (rcPre (cfgS4 20#u64 s') RT) b))
    {b : U64} (hb : Aligned b) (hp : Pin2 b.val) :
    bL.mem y2 b = bL.mem (w1S KB IB 1 r wNow mt sl uw) b := by
  have cw := cfg_writes (bud := 20#u64) (y := s') tcbRT
  have hk2 : bL.ksb (rcPre (cfgS4 20#u64 s') RT) = KB := cw.1.symm.trans hk1
  have hc2 : bL.cpu (rcPre (cfgS4 20#u64 s') RT) = 0#u64 := cw.2.1.symm.trans hc1
  have kSU : bL.ksb (witSuN 5#u64 7#u64 r wNow mt sl uw) = KB := rfl
  have cSU : bL.cpu (witSuN 5#u64 7#u64 r wNow mt sl uw) = 0#u64 := rfl
  have n1 : ¬ WitW b := fun h => y2W_apart (witW_num h) hp
  have n2 : ¬ ScW (witSuN 5#u64 7#u64 r wNow mt sl uw) b := fun h => y2W_apart (scw_num kSU cSU nx53_boot h) hp
  have n3 : ¬ AW b := fun h => y2W_apart (aw_num h) hp
  have n4 : ¬ ((¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨ SchedResW (rcPre (cfgS4 20#u64 s') RT) b) :=
    fun h => y2W_apart (wr_num hk2 hc2 h) hp
  rw [hW2.2.2 b hb n4, keep4 tcbRT hb n3, hW1.2.2 b hb n2, hop0 hb n1]

end hops

end

end Fl4ProofsA64.P3.Wit

