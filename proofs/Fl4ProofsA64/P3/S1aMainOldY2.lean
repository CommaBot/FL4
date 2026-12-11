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
  (SCb ≤ v ∧ v < SCb + 128) ∨ v = RTb + 3440 ∨ v = RTb + 3448 ∨ v = RTb + 3520 ∨ v = RTb + 3432 ∨ v = RTb + 3368 ∨ v = IBn + 3440 ∨
  v = RRb ∨ v = RRb + 8 ∨ v = RRb + 32 ∨ v = RRb + 40 ∨ v = RRb + 64 ∨ v = RRb + 72 ∨ v = RRb + 96 ∨ v = RRb + 104 ∨
  v = RRb + 88 ∨ v = RRb + 120 ∨
  v = KBn + 223488 + 40 ∨ v = KBn + 223488 + 48 ∨ v = KBn + 223488 + 32 ∨ v = KBn + 223488 + 4256 ∨
  v = KBn + 223488 + 8 ∨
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

section assemble
variable {r mt sl : U64} {uw : U64 → U64}

local notation "S1" => w1S KB IB 1 r wNow mt sl uw

/-- **`MainOld` at `y2` on the boot parameters** (module docstring): the pinned words come from the boot state through `y2_keep`, the new SchedContext's words from `cfg_two_step`. -/
theorem mainOld_of_y2 (t : U64) {g' : S1aG BS} {s' y2 : BS}
    (hk1 : bL.ksb s' = KB) (hc1 : bL.cpu s' = 0#u64)
    (hW1 : WritesIn bst (witSuN 5#u64 7#u64 r wNow mt sl uw) s' (ScW (witSuN 5#u64 7#u64 r wNow mt sl uw)))
    (hW2 : WritesIn bst (rcPre (cfgS4 20#u64 s') RT) y2 (fun b => (¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨
      SchedResW (rcPre (cfgS4 20#u64 s') RT) b))
    (hscIn : bwv UTb ∈ g'.H.scs) (hrscIn : bwv SCb ∈ g'.H.scs)
    (r1 : bL.rperiod y2 (bwv UTb) = 0#u64) (r2 : bL.rmax y2 (bwv UTb) = 2#u64) (r3 : bL.rhead y2 (bwv UTb) = 0#u64)
    (r4 : bL.rtail y2 (bwv UTb) = 1#u64)
    (r5 : bL.refill y2 (bwv UTb) 0#u64 = { time := wNow, amount := 20000#u64 })
    (r6 : bL.refill y2 (bwv UTb) 1#u64 = { time := wNow, amount := 0#u64 })
    (r7 : bL.mem y2 (scCoreA (bwv UTb)) = bwv 0) (r9 : bL.mem y2 (wa (bwv UTb) layout.sc.SPORADIC) = 0#u64)
    (r10 : bL.mem y2 (scTcbA (bwv UTb)) = 0#u64)
    (cap : capA bst y2 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64) :
    MainOld g'.H (mainBootP t sl) y2 := by
  have B := mainBoot_old (t := t) (sl := sl) (r := r) (mt := mt) (uw := uw)
  have cw := cfg_writes (bud := 20#u64) (y := s') tcbRT
  have hk2 : bL.ksb y2 = KB := by rw [hW2.1]; exact hk1
  have hc2 : bL.cpu y2 = 0#u64 := by rw [hW2.2.1]; exact hc1
  have K : ∀ b : U64, b.val % 8 = 0 → Pin2 b.val → bL.mem y2 b = bL.mem S1 b :=
    fun b h8 hp => y2_keep hk1 hc1 hW1 hW2 (by unfold Aligned; exact h8) hp
  have keepV : ∀ {b : U64} {n : Nat}, b.val = n → n % 8 = 0 → Pin2 n → bL.mem y2 b = bL.mem S1 b :=
    fun {b n} hv h8 hp => K b (by rw [hv]; exact h8) (by rw [hv]; exact hp)
  have vRTw : (RT).val = RTb := vRT
  have rt : ∀ (k : U64) (n : Nat), k.val = n → n < 4096 → (wa RT k).val = RTb + n := fun k n hk hn => by
    rw [waL _ _ n hk (by rw [vRT]; omega), vRT]
  have sc : ∀ (k : U64) (n : Nat), k.val = n → n < 128 → (wa (bwv SCb) k).val = SCb + n := fun k n hk hn => by
    rw [waL _ _ n hk (by rw [vSC]; omega), vSC]
  have slotKeep : ∀ k : U64, k.val ≤ 3 → capA bst y2 (mainSlot (bwv RRb) k) = capA bst S1 (mainSlot (bwv RRb) k) := fun k hk => by
    have v := boot_slotVal k (by omega)
    have v8 : (wa (mainSlot (bwv RRb) k) 8#u64).val = RRb + 32 * k.val + 8 := by
      rw [waL _ _ 8 (by simp) (by rw [v]; omega), v]
    unfold capA
    rw [keepV v (by omega) (by unfold Pin2; omega), keepV v8 (by omega) (by unfold Pin2; omega)]
  have nxKeep : ∀ k : U64, k.val = 2 ∨ k.val = 3 →
      bL.mem y2 (wa (mainSlot (bwv RRb) k) 24#u64) = bL.mem S1 (wa (mainSlot (bwv RRb) k) 24#u64) := fun k hk => by
    have v := boot_slotVal k (by omega)
    have v24 : (wa (mainSlot (bwv RRb) k) 24#u64).val = RRb + 32 * k.val + 24 := by
      rw [waL _ _ 24 (by simp) (by rw [v]; omega), v]
    exact keepV v24 (by omega) (by unfold Pin2; omega)
  have scK : ∀ o : U64, o.val < 128 → o.val % 8 = 0 → bL.mem y2 (wa (bwv SCb) o) = bL.mem S1 (wa (bwv SCb) o) :=
    fun o h1 h8 => keepV (sc o o.val rfl h1) (by omega) (by unfold Pin2; omega)
  have rtraK : ∀ i : U64, i.val < 2 → bL.mem y2 (rtA (bwv SCb) i) = bL.mem S1 (rtA (bwv SCb) i) ∧
      bL.mem y2 (raA (bwv SCb) i) = bL.mem S1 (raA (bwv SCb) i) := fun i hi => by
    have v := rtA_raA_val (sc := bwv SCb) (i := i) (by rw [vSC]) (by rw [vSC]; norm_num) hi
    exact ⟨keepV v.1 (by rw [vSC]; omega) (by rw [vSC]; unfold Pin2; omega),
      keepV v.2 (by rw [vSC]; omega) (by rw [vSC]; unfold Pin2; omega)⟩
  have hkS : bL.ksb S1 = KB := rfl
  have hcS : bL.cpu S1 = 0#u64 := rfl
  have nodeEq : ∀ o : U64, bL.nodeA y2 o = bL.nodeA S1 o := fun o => by
    show bL.nodeAt y2 (bL.cpu y2) o = bL.nodeAt S1 (bL.cpu S1) o
    rw [hc2, hcS, nodeAt_of_ksb (hk2.trans hkS.symm)]
  have nodeKeep : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Pin2 (KBn + 223488 + o.val) →
      bL.mem y2 (bL.nodeA y2 o) = bL.mem S1 (bL.nodeA S1 o) := fun o ho h8 hp => by
    rw [nodeEq o]
    exact keepV (nodeA_valKB hkS hcS ho) (by omega) hp
  have hid : (bwv (IB : U64).val).val = IBn := by
    rw [bwv_val (by rw [ibv]; norm_num), ibv]
  have e1000 : mainSlot (bwv RRb) 1000#u64 = bwv (RRb + 32 * 1000) :=
    UScalar.eq_of_val_eq (by rw [boot_slotVal 1000#u64 (by simp), bwv_val (by norm_num)]; simp)
  have rq : (rqOff 255#u64).val = 4256 := by unfold rqOff w64; rfl
  exact
    { slFh := (slotKeep 0#u64 (by simp)).trans B.slFh
      slTcb := (slotKeep 1#u64 (by simp)).trans B.slTcb
      slCn := (slotKeep 2#u64 (by simp)).trans B.slCn
      slVs := (slotKeep 3#u64 (by simp)).trans B.slVs
      slSc := by
        show capA bst y2 (mainSlot (bwv RRb) 1000#u64) = .SchedContext (bwv UTb) 7#u64
        rw [e1000]; exact cap
      nxCn := (nxKeep 2#u64 (Or.inl (by simp))).trans B.nxCn
      nxVs := (nxKeep 3#u64 (Or.inr (by simp))).trans B.nxVs
      rMcp := (keepV (rt 3440#u64 3440 (by simp) (by norm_num)) (by norm_num) (by unfold Pin2; omega)).trans B.rMcp
      rPrio := (keepV (b := wa RT 3448#u64) (rt 3448#u64 3448 (by simp) (by norm_num)) (by norm_num) (by unfold Pin2; omega)).trans B.rPrio
      rAff := (keepV (b := wa RT 3520#u64) (rt 3520#u64 3520 (by simp) (by norm_num)) (by norm_num) (by unfold Pin2; omega)).trans
        (B.rAff.trans (hcS.trans hc2.symm))
      rDom := (keepV (b := wa RT 3432#u64) (rt 3432#u64 3432 (by simp) (by norm_num)) (by norm_num) (by unfold Pin2; omega)).trans B.rDom
      rBntfn := (keepV (b := wa RT 3368#u64) (rt 3368#u64 3368 (by simp) (by norm_num)) (by norm_num) (by unfold Pin2; omega)).trans B.rBntfn
      rscSpor := (scK layout.sc.SPORADIC (by simp [layout.sc.SPORADIC]) (by simp [layout.sc.SPORADIC])).trans B.rscSpor
      scTcb := r10
      scCore := r7.trans (by rw [hc2]; rfl)
      scSpor := r9
      scPeriod := r1
      scMax := r2
      scHead := r3
      scTail := r4
      scR0 := ⟨congrArg sporadic.Refill.time r5, congrArg sporadic.Refill.amount r5⟩
      scR1 := ⟨congrArg sporadic.Refill.time r6, congrArg sporadic.Refill.amount r6⟩
      rscMax := (scK layout.sc.REFILL_MAX (by simp) (by simp)).trans B.rscMax
      rscMax0 := B.rscMax0
      rscMx2 := B.rscMx2
      rscHi2 := B.rscHi2
      rscTi2 := B.rscTi2
      rscHead := (scK layout.sc.REFILL_HEAD (by simp) (by simp)).trans B.rscHead
      rscTail := (scK layout.sc.REFILL_TAIL (by simp) (by simp)).trans B.rscTail
      rscPeriod := (scK layout.sc.PERIOD (by simp) (by simp)).trans B.rscPeriod
      rscRh := ⟨((rtraK 0#u64 (by simp)).1).trans B.rscRh.1, ((rtraK 0#u64 (by simp)).2).trans B.rscRh.2⟩
      rscRt := ⟨((rtraK 1#u64 (by simp)).1).trans B.rscRt.1, ((rtraK 1#u64 (by simp)).2).trans B.rscRt.2⟩
      consumed := (nodeKeep layout.node.CONSUMED (by simp) (by simp) (by simp [Pin2])).trans B.consumed
      curTime := (nodeKeep layout.node.CUR_TIME (by simp) (by simp) (by simp [Pin2])).trans B.curTime
      q255 := by
        show bL.mem y2 (bL.nodeA y2 (rqOff 255#u64)) = _
        exact (nodeKeep (rqOff 255#u64) (by rw [rq]; norm_num) (by rw [rq]) (by rw [rq]; unfold Pin2; omega)).trans B.q255
      idleSc := fun h => B.idleSc ((nodeKeep layout.node.IDLE_SC (by simp) (by simp) (by simp [Pin2])).symm.trans h)
      idleScNew := fun h => B.idleScNew ((nodeKeep layout.node.IDLE_SC (by simp) (by simp) (by simp [Pin2])).symm.trans h)
      idleW := by
        show bL.mem y2 (bL.nodeA y2 layout.node.IDLE_THREAD) = _
        exact (nodeKeep layout.node.IDLE_THREAD (by simp [layout.node.IDLE_THREAD]) (by simp [layout.node.IDLE_THREAD])
          (by simp [Pin2, layout.node.IDLE_THREAD])).trans B.idleW
      domTime := by
        show bL.mem y2 (wa (bL.ksb y2) layout.ks.DOMAIN_TIME) = _
        rw [hk2]
        exact (keepV (b := wa KB layout.ks.DOMAIN_TIME) (n := KBn + 16) (by rw [waL _ _ 16 (by simp) (by rw [kbv]; norm_num), kbv])
          (by norm_num) (by unfold Pin2; omega)).trans B.domTime
      domTime0 := B.domTime0
      curDom := by
        show bL.mem y2 (wa (bL.ksb y2) layout.ks.CUR_DOMAIN) = _
        rw [hk2]
        exact (keepV (b := wa KB layout.ks.CUR_DOMAIN) (n := KBn + 8) (by rw [waL _ _ 8 (by simp) (by rw [kbv]; norm_num), kbv])
          (by norm_num) (by unfold Pin2; omega)).trans B.curDom
      rscIn := hrscIn
      scIn := hscIn
      idlMcp := by
        have v : (wa (mainBootP t sl).idl 3440#u64).val = IBn + 3440 := by
          rw [waL _ _ 3440 (by simp) (by show (bwv (IB : U64).val).val + 3440 < _; rw [hid]; norm_num)]
          show (bwv (IB : U64).val).val + 3440 = _
          rw [hid]
        rw [keepV v (by norm_num) (by unfold Pin2; omega)]
        exact B.idlMcp
      dScs := B.dScs
      scAl := B.scAl
      rscAl := B.rscAl
      sc0 := B.sc0
      rsc0 := B.rsc0
      cnAl := B.cnAl
      cn0 := B.cn0
      ksbAl := by rw [hk2]; exact B.ksbAl }

end assemble

theorem hid_val : (bwv (IB : U64).val).val = IBn := by
  rw [bwv_val (by rw [ibv]; norm_num), ibv]

section heap

/-- **The heap after step 1**: its non-new part is the witness heap with the kernel tables (`hframe`); the boot objects keep their kind. -/
theorem y2_heap (r mt sl : U64) (uw : U64 → U64) {g' : S1aG BS} (hframe : ∀ x, x ≠ bwv UTb → g'.H x = (KtH (w1H KB IB 1) {bwv KTb}) x)
    (hsc : g'.H (bwv UTb) = some (.sc 7#u64)) :
    bwv SCb ∈ g'.H.scs ∧ (∀ u ∈ g'.H.tcbs, u = bwv (IB : U64).val ∨ u = bwv RTb) := by
  have hnot : ∀ x : U64, x ≠ bwv KTb → KtH (w1H KB IB 1) {bwv KTb} x = (w1H KB IB 1) x := fun x hx =>
    Heap.add_of_not (H := w1H KB IB 1) (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) (q := x) (by simpa using hx)
  have ne : ∀ x : U64, x.val ≠ UTb → x.val ≠ KTb → g'.H x = (w1H KB IB 1) x := fun x h1 h2 => by
    rw [hframe x (fun e => h1 (by rw [e, vUT])), hnot x (fun e => h2 (by rw [e, vKT]))]
  constructor
  · obtain ⟨z, hz⟩ := (mainBoot_old (t := 0#u64) (sl := sl) (r := r) (mt := mt) (uw := uw)).rscIn
    exact ⟨z, by
      rw [ne (bwv SCb) (by rw [vSC]; norm_num) (by rw [vSC]; norm_num)]
      exact hz⟩
  · intro u hu
    have hu' : g'.H u = some .tcb := hu
    by_cases h1 : u.val = UTb
    · exfalso
      have : u = bwv UTb := UScalar.eq_of_val_eq (by rw [h1, vUT])
      rw [this, hsc] at hu'
      cases hu'
    · by_cases h2 : u.val = KTb
      · exfalso
        have : u = bwv KTb := UScalar.eq_of_val_eq (by rw [h2, vKT])
        rw [hframe u (fun e => h1 (by rw [e, vUT])), this] at hu'
        unfold KtH at hu'
        rw [Heap.add_of_mem (by simp)] at hu'
        cases hu'
      · have hw : (w1H KB IB 1) u = some .tcb := by rw [← ne u h1 h2]; exact hu'
        rcases w1H_tcbs lay1 (show u ∈ (w1H KB IB 1).tcbs from hw) with ⟨c, hc1, e⟩ | e
        · left
          have c0 : c = 0 := by omega
          subst c0
          apply UScalar.eq_of_val_eq
          rw [e, hid_val, ibv] <;> simp
        · right
          exact UScalar.eq_of_val_eq (by rw [e, vRT])

end heap

end

end Fl4ProofsA64.P3.Wit

