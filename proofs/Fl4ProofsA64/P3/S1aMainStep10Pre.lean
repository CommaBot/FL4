import Fl4ProofsA64.P3.S1aMainRun9
import Fl4ProofsA64.P3.S1aWaitStep

/-!
P3 (aarch64, W36 slot 1): **the entry facts of mainline step 10** that are not already words of step 9's exit.

* `main10_geom`: the placement premises of `rc_wait_step` for the endpoint at `UTb + 8192`.
* `main10_q`: the ready queue of priority 255 is `[t]`, from `Q255Words` at the state.

Premises: hypotheses only. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "EP" => (bwv (UTb + 8192))

/-- **The endpoint's placement at the main-line addresses**, at any state with the boot kernel base and core `0`. -/
theorem main10_geom {x : BS} {T Cs Ω : Set U64} {idl : U64} (hk : bL.ksb x = KB) (hc : bL.cpu x = 0#u64) (h0 : (0#u64 : U64) ∈ Cs)
    (hT : TcbPlaced T) (out : ∀ b, Aligned b → InObj EP .ep b → OutsideObjs bst T Cs x b ∧ b ∉ Ω)
    (ks : KsDisj (wa KB layout.ks.DOMAIN_TIME) idl RT TT (bwv RRb)) :
    EpPlaced T EP ∧
    (∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ epHeadA EP ∧ bL.nodeAt x (bL.cpu x) o ≠ epTSA EP) ∧
    (epHeadA EP ∉ Ω ∧ epTSA EP ∉ Ω) ∧ Aligned (wa (bL.ksb x) layout.ks.DOMAIN_TIME) ∧
    ¬ WaitIpcW bst x EP RT (wa (bL.ksb x) layout.ks.DOMAIN_TIME) := by
  have vE : (EP).val = UTb + 8192 := bwv_val (by norm_num)
  have e4 : (UTb + 8192) % 4096 = 0 := by norm_num
  have fits : (EP).val + 16 ≤ 2 ^ 64 := by rw [vE]; norm_num
  have vH : (epHeadA EP).val = UTb + 8192 := by rw [epHeadA_val, vE]
  have vS : (epTSA EP).val = UTb + 8192 + 8 := by
    have t8 : (layout.ep.TAIL_STATE : U64).val = 8 := by simp [layout.ep.TAIL_STATE]
    unfold epTSA
    rw [waV (by rw [vE, t8]; norm_num), vE, t8]
  have aH : Aligned (epHeadA EP) := by unfold Aligned; rw [vH]
  have aS : Aligned (epTSA EP) := by unfold Aligned; rw [vS]
  have kinds : (2 : Nat) ^ HKind.ep.bits = 16 := rfl
  have oH := out _ aH ⟨by rw [vH, vE], by rw [vH, vE, kinds]; omega⟩
  have oS := out _ aS ⟨by rw [vS, vE]; omega, by rw [vS, vE, kinds]; omega⟩
  have below : ∀ o : U64, o.val < 4288 → (bL.nodeAt x (bL.cpu x) o).val < RRb := fun o ho =>
    layout3_nodes (r := 0#u64) (now := 0#u64) (mt := 0#u64) (sl := 0#u64) (uw := fun _ => 0#u64) lay1 hk hc ho
  have ru : RRb + 2 ^ 18 ≤ UTb := rrb_le_utb
  have vD : (wa (bL.ksb x) layout.ks.DOMAIN_TIME).val = KBn + 16 := by
    have d16 : (layout.ks.DOMAIN_TIME : U64).val = 16 := by simp [layout.ks.DOMAIN_TIME]
    rw [hk, waV (by rw [kbv, d16]; norm_num), kbv, d16]
  have vN : (bL.nodeAt x (bL.cpu x) layout.node.SCHED_ACTION).val = KBn + 223488 + 16 := by
    have hb : bL.nodeBase x 0#u64 = KBn + 223488 := by
      unfold LawfulStore.nodeBase
      rw [hk]
      simp
    have np : NodePlaced bst ∅ x (bL.cpu x) := by
      rw [hc]
      refine ⟨?_, ?_, fun u hu => absurd hu (by simp)⟩
      · rw [hb]
      · rw [hb]; norm_num
    rw [nodeAt_val np (by rw [act_val]; omega), hc, hb, act_val]
  have hn : KBn + 223488 + 16 < RRb := vN ▸ below _ (by rw [act_val]; omega)
  have aD : Aligned (wa (bL.ksb x) layout.ks.DOMAIN_TIME) := by unfold Aligned; rw [vD]
  refine ⟨⟨by rw [vE], fits, fun t ht => ?_⟩, fun o ho => ⟨fun e => ?_, fun e => ?_⟩, ⟨oH.2, oS.2⟩, aD, ?_⟩
  · have a := (hT t ht).align
    have h1 := oH.1.2.1 t ht
    have h2 := oS.1.2.1 t ht
    rw [vH] at h1
    rw [vS] at h2
    rw [vE]
    omega
  · have := below o ho; rw [e, vH] at this; omega
  · have := below o ho; rw [e, vS] at this; omega
  · have rt : (RT).val = RTb := vRT
    have ta := (tcbAddr_lit (u := RT) rt (by norm_num) (by norm_num) (by norm_num))
    have fld : ∀ K : U64, K.val < 4096 → wa (bL.ksb x) layout.ks.DOMAIN_TIME ≠ wa RT K := fun K hK e => by
      have v := congrArg UScalar.val e
      rw [field_val ta hK, vD] at v
      have := ks.kr
      rw [← hk, vD, rt] at this
      rw [rt] at v
      omega
    rintro (h | h | h | h | h | h | h | h)
    · rw [stA_eq] at h; exact fld _ (by simp) h
    · exact fld _ (by simp) h
    · exact fld _ (by simp) h
    · have v := congrArg UScalar.val h; rw [vD, vN] at v; omega
    · exact fld 3496#u64 (by simp) h
    · exact fld 3504#u64 (by simp) h
    · have v := congrArg UScalar.val h; rw [vD, vH] at v; omega
    · have v := congrArg UScalar.val h; rw [vD, vS] at v; omega

/-- **The queue of priority 255 is `[t]`** in any queue function of the state that satisfies the invariant. -/
theorem main10_q {x : BS} {T Cs Ω : Set U64} {H : Heap} {Q : U64 → U64 → List U64} {R : U64 → List U64} {t : U64}
    (h : SchedQueuesInv bst T Cs Ω H x Q R) (ht : t ∈ T) (W : Q255Words (st := bst) x (bL.cpu x) t) :
    Q (bL.cpu x) 255#u64 = [t] :=
  ReadyQueues.eq_single_of_words h.tcbs (h.ready _ h.cur) ht W

end

end Fl4ProofsA64.P3.Wit
