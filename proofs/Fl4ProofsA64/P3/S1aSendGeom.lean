import Fl4ProofsA64.P3.S1aSendWakeStep
import Fl4ProofsA64.P3.S1aMain8

/-!
P3 (aarch64, W36 slot 5): **the placement premises of steps 10–11 on the main-line layout** (`send_geom`): the endpoint `e = UTb + 8192` of step 9, the two
SchedContext words the steps read (`rsc = SCb`, `t`'s SC `UTb`) and the two kernel-state words lie apart from the endpoint, the two TCBs and the node block.

Premises: hypotheses only (`Main8`, whose parameters are `mainP8 sl y5`). No [S]/[J]. Not covered: `heΩ` (`e`'s words are not in the heap's `omega`: the Endpoint
retype's exit gives it). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit
  Fl4ProofsA64.P3.Wit Fl4ProofsA64.P3.Endp

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "E" => (bwv (UTb + 8192))

/-- **Where the words lie**, from the placement facts alone (module docstring). -/
theorem send_geom_of {H : Heap} {y : BS} (hk : bL.ksb y = KB) (hc : bL.cpu y = 0#u64)
    (dRsc : MainDisj bst y RT TT (bwv SCb) (bwv RRb)) (dSc : MainDisj bst y RT TT (bwv UTb) (bwv RRb))
    (ksDT : KsDisj (wa (bL.ksb y) layout.ks.DOMAIN_TIME) (bwv (IB : U64).val) RT TT (bwv RRb))
    (ksCD : KsDisj (wa (bL.ksb y) layout.ks.CUR_DOMAIN) (bwv (IB : U64).val) RT TT (bwv RRb))
    (tcbs : ∀ u ∈ H.tcbs, u = bwv (IB : U64).val ∨ u = RT ∨ u = TT) :
    (∀ b, b = sporA (bwv SCb) ∨ b = maxA (bwv UTb) ∨ b = wa (bL.ksb y) layout.ks.CUR_DOMAIN ∨
        b = wa (bL.ksb y) layout.ks.DOMAIN_TIME →
      Aligned b ∧ OutsideEpTcb E RT b ∧ (∀ K : U64, K.val < 4096 → b ≠ wa TT K) ∧
        (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt y (bL.cpu y) o)) ∧
    (∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ epHeadA E ∧ bL.nodeAt y (bL.cpu y) o ≠ epTSA E) ∧
    EpPlaced H.tcbs E := by
  have vE : (E : U64).val = UTb + 8192 := bwv_val (by norm_num)
  have vS : (bwv SCb).val = SCb := vSC
  have vU : (bwv UTb).val = UTb := Wit.vUT
  have vR : (RT : U64).val = RTb := vRT
  have vT : (TT : U64).val = UTb + 4096 := bwv_val (by norm_num)
  have nodeV : ∀ o : U64, o.val < 4288 → (bL.nodeAt y (bL.cpu y) o).val = (KB : U64).val + 223488 + o.val := fun o ho => by
    have hb : bL.nodeBase y 0#u64 = (KB : U64).val + 223488 := by
      unfold LawfulStore.nodeBase
      rw [hk]
      simp
    have np : NodePlaced bst ∅ y (bL.cpu y) := by
      rw [hc]
      refine ⟨?_, ?_, fun u hu => absurd hu (by simp)⟩
      · rw [hb]; norm_num
      · rw [hb]; norm_num
    rw [nodeAt_val np ho, hc, hb]
  have ksV : ∀ k : U64, k.val ≤ 16 → (wa (bL.ksb y) k).val = (KB : U64).val + k.val := fun k hk' => by
    rw [hk, core.num.U64.wrapping_add_val_eq, kbv]
    rw [show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  have ev : ∀ {a b : U64}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg UScalar.val e)
  have hHead : (epHeadA E).val = UTb + 8192 := by rw [epHeadA_val]; exact vE
  have hTS : (epTSA E).val = UTb + 8192 + 8 := by
    unfold epTSA layout.ep.TAIL_STATE
    rw [core.num.U64.wrapping_add_val_eq, vE]
    norm_num [U64.size_def, U64.numBits]
  have hRT : TcbAddr RT := dRsc.tr
  have hTT : TcbAddr TT := dRsc.tt
  have vSp : (sporA (bwv SCb)).val = SCb + 64 := by
    unfold sporA layout.sc.SPORADIC
    rw [core.num.U64.wrapping_add_val_eq, vS]
    norm_num [U64.size_def, U64.numBits]
  have vMx : (maxA (bwv UTb)).val = UTb + 72 := by
    unfold maxA layout.sc.REFILL_MAX
    rw [core.num.U64.wrapping_add_val_eq, vU]
    norm_num [U64.size_def, U64.numBits]
  have nSc : SCb + 128 ≤ UTb := by norm_num
  have nKB : KBn + 223488 + 4288 ≤ UTb := by norm_num
  have nKS : KBn + 24 ≤ SCb := by norm_num
  have words : ∀ b : U64, (b.val + 8 ≤ UTb + 8192 ∨ UTb + 8192 + 16 ≤ b.val) →
      (b.val < (RT : U64).val ∨ (RT : U64).val + 4096 ≤ b.val) → (b.val < (TT : U64).val ∨ (TT : U64).val + 4096 ≤ b.val) →
      OutsideEpTcb E RT b ∧ (∀ K : U64, K.val < 4096 → b ≠ wa TT K) := fun b he hr ht => by
    refine ⟨⟨ev (by rw [hHead]; omega), ev (by rw [hTS]; omega), fun K hK => ev ?_⟩, fun K hK => ev ?_⟩
    · rw [field_val hRT hK]; omega
    · rw [field_val hTT hK]; omega
  refine ⟨fun b hb => ?_, fun o ho => ?_, ?_⟩
  · have sR := dRsc.scR
    have sT := dRsc.scT
    have uR := dSc.scR
    have uT := dSc.scT
    change (bwv SCb).val + 128 ≤ (RT : U64).val ∨ (RT : U64).val + 4096 ≤ (bwv SCb).val at sR
    change (bwv SCb).val + 128 ≤ (TT : U64).val ∨ (TT : U64).val + 4096 ≤ (bwv SCb).val at sT
    change (bwv UTb).val + 128 ≤ (RT : U64).val ∨ (RT : U64).val + 4096 ≤ (bwv UTb).val at uR
    change (bwv UTb).val + 128 ≤ (TT : U64).val ∨ (TT : U64).val + 4096 ≤ (bwv UTb).val at uT
    rw [vS] at sR sT
    rw [vU] at uR uT
    have ksAl : (KB : U64).val % 8 = 0 := by rw [kbv]
    have ks : ∀ k : U64, k.val ≤ 16 → k.val % 8 = 0 → KsDisj (wa (bL.ksb y) k) (bwv (IB : U64).val) RT TT (bwv RRb) →
        Aligned (wa (bL.ksb y) k) ∧ OutsideEpTcb E RT (wa (bL.ksb y) k) ∧
          (∀ K : U64, K.val < 4096 → wa (bL.ksb y) k ≠ wa TT K) ∧
          (∀ o : U64, o.val < 4288 → wa (bL.ksb y) k ≠ bL.nodeAt y (bL.cpu y) o) := by
      intro k hk16 hk8 d
      have kv := ksV k hk16
      have dr := d.kr
      have dt := d.kt
      change (wa (bL.ksb y) k).val < (RT : U64).val ∨ (RT : U64).val + 4096 ≤ (wa (bL.ksb y) k).val at dr
      change (wa (bL.ksb y) k).val < (TT : U64).val ∨ (TT : U64).val + 4096 ≤ (wa (bL.ksb y) k).val at dt
      rw [kbv] at kv
      have w := words (wa (bL.ksb y) k) (Or.inl (by rw [kv]; omega)) dr dt
      refine ⟨by unfold Aligned; rw [kv]; rw [kbv] at ksAl; omega, w.1, w.2, fun o ho => ev ?_⟩
      rw [kv, nodeV o ho, kbv]; omega
    rcases hb with rfl | rfl | rfl | rfl
    · have al : Aligned (sporA (bwv SCb)) := by
        unfold Aligned; rw [vSp]
      have w := words (sporA (bwv SCb)) (Or.inl (by rw [vSp]; omega)) (by rw [vSp]; omega) (by rw [vSp]; omega)
      refine ⟨al, w.1, w.2, fun o ho => ev ?_⟩
      have n := dRsc.nSc o ho
      change _ < (bwv SCb).val ∨ (bwv SCb).val + 128 ≤ _ at n
      rw [vS] at n
      rw [vSp]; omega
    · have al : Aligned (maxA (bwv UTb)) := by
        unfold Aligned; rw [vMx]
      have w := words (maxA (bwv UTb)) (Or.inl (by rw [vMx]; omega)) (by rw [vMx]; omega) (by rw [vMx]; omega)
      refine ⟨al, w.1, w.2, fun o ho => ev ?_⟩
      have n := dSc.nSc o ho
      change _ < (bwv UTb).val ∨ (bwv UTb).val + 128 ≤ _ at n
      rw [vU] at n
      rw [vMx]; omega
    · exact ks _ (by simp [layout.ks.CUR_DOMAIN]) (by simp [layout.ks.CUR_DOMAIN]) ksCD
    · exact ks _ (by simp [layout.ks.DOMAIN_TIME]) (by simp [layout.ks.DOMAIN_TIME]) ksDT
  · have n := nodeV o ho
    rw [kbv] at n
    exact ⟨ev (by rw [hHead, n]; omega), ev (by rw [hTS, n]; omega)⟩
  · refine
      { align := by rw [vE]
        fits := by rw [vE]; norm_num
        disj := fun u hu => ?_ }
    rw [vE]
    rcases tcbs u hu with rfl | rfl | rfl
    · show (bwv (IB : U64).val).val + 2 ^ 12 ≤ UTb + 8192 ∨ UTb + 8192 + 16 ≤ (bwv (IB : U64).val).val
      have vi : (bwv (IB : U64).val).val = (IB : U64).val := bwv_val (by rw [ibv]; norm_num)
      rw [vi, ibv]; norm_num
    · show (RT : U64).val + 2 ^ 12 ≤ UTb + 8192 ∨ UTb + 8192 + 16 ≤ (RT : U64).val
      rw [vR]; norm_num
    · show (TT : U64).val + 2 ^ 12 ≤ UTb + 8192 ∨ UTb + 8192 + 16 ≤ (TT : U64).val
      rw [vT]; exact Or.inl (by norm_num)

/-- **`send_geom_of` at a `Main8` state.** -/
theorem send_geom {H : Heap} {sl : U64} {y5 y : BS} (M : Main8 H (mainP8 sl y5) y) :
    (∀ b, b = sporA (bwv SCb) ∨ b = maxA (bwv UTb) ∨ b = wa (bL.ksb y) layout.ks.CUR_DOMAIN ∨
        b = wa (bL.ksb y) layout.ks.DOMAIN_TIME →
      Aligned b ∧ OutsideEpTcb E RT b ∧ (∀ K : U64, K.val < 4096 → b ≠ wa TT K) ∧
        (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt y (bL.cpu y) o)) ∧
    (∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ epHeadA E ∧ bL.nodeAt y (bL.cpu y) o ≠ epTSA E) ∧
    EpPlaced H.tcbs E :=
  send_geom_of M.ksb M.cpu0 M.dRsc M.dSc M.ksDT M.ksCD M.tcbs

end Fl4ProofsA64.P3
