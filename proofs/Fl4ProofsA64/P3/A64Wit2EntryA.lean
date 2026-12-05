/-
P3 (aarch64, A64-P3 non-vacuity witness 2, W4 entry facts, part 1): **the `FAULT_IP` write and the budget prefix are
no-ops at the witness.**

* the witness's root TCB carries `FAULT_IP = NEXT_IP - 4` (`witRegs`, `witRtW 528`), so the entry's `FAULT_IP` write
  (`syscallFront_refinesA`) leaves the state alone (`wit_faultIP_id`);
* the timestamp's raw read is the stored `CUR_TIME` (the witness's `now` is the first raw-counter sample,
  `wNow`), so `update_timestamp` rewrites the words it reads (`wit_timestamp_id`).

Named premises: none beyond the record (`JSyscallA` at `witS`, `NowAgreeA`). New module.
-/
import Fl4ProofsA64.P3.A64WitTopA
import Fl4ProofsA64.P3.A64Wit2PlatA
import Fl4ProofsA64.P3.A64Wit2BudgetA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

variable {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64}

local notation "S2" => witSc c0 r now mt sl uw
local notation "RT" => (bwv RTb)

theorem bwr_self (s : BS) (b : U64) : bL.wr s b (bL.mem s b) = s := by
  cases s with
  | mk m kb cpu =>
    show (⟨Function.update m b (m b), kb, cpu⟩ : BS) = ⟨m, kb, cpu⟩
    rw [Function.update_eq_self]

/-- Any register word of the root TCB. -/
theorem wit_regWord (i : U64) (hi : i.val < 37) : bL.mem S2 (regWA RT i) = witRtW c0 (256 + 8 * i.val) := by
  have v : (regWA RT i).val = RTb + (256 + 8 * i.val) := by
    have h := Endp.regA_val (t := RT) (i := i) rtAddr hi
    rw [vRT] at h
    show (Endp.regA RT i).val = _
    omega
  exact wit_rtWords _ _ (by omega) (by omega) (by rw [v, vRT])

/-- **The `FAULT_IP` write is a no-op at the witness.** -/
theorem wit_faultIP_id :
    bL.wr S2 (Endp.regA (bL.curW S2) layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem S2 (regWA (bL.curW S2) layout.reg.NEXT_IP)) 4#u64) = S2 := by
  rw [curW2]
  have e1 : bL.mem S2 (regWA RT layout.reg.NEXT_IP) = bwv 4194304 := by
    rw [wit_regWord _ (by simp)]
    simp [witRtW, rtW]
  have e2 : bL.mem S2 (Endp.regA RT layout.reg.FAULT_IP) = 4194300#u64 := by
    have := wit_regWord (c0 := c0) (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) layout.reg.FAULT_IP (by simp)
    exact this.trans (by simp [witRtW])
  have e3 : core.num.U64.wrapping_sub (bwv 4194304) 4#u64 = 4194300#u64 := by
    first | decide | rfl
  rw [e1, e3, ← e2]
  exact bwr_self _ _


/-! ## The clock: the witness's `now` is the first raw sample -/

/-- The first raw-counter sample after boot (`fl4ReadRawCounter` on `initASt`'s machine state). -/
def wTick : Fl4SpecA64.Ticks :=
  Fl4SpecA64.fl4RawCounterOracle ((Fl4SpecA64.initASt (Z := Unit)).machineState.timeState + 1)

/-- The witness's `now`: the stored `CUR_TIME` and the last observation are the next raw sample. -/
def wNow : U64 := ⟨wTick⟩

theorem wit_rawNext {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} :
    Sched.rawNextA (witSAc c0 wNow mt sl uw).machineState = wTick := rfl

theorem wit_counterStep {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} : Sched.CounterStepA (witSAc c0 wNow mt sl uw) := by
  unfold Sched.CounterStepA
  exact BitVec.le_refl _

theorem wit_hNow (O : Wit2.OpaqueWA) {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} :
    Fl4SpecA64.fl4ReadRawCounter (witSAc c0 wNow mt sl uw).machineState =
      Fl4SpecA64.getCurrentTime (witSAc c0 wNow mt sl uw).machineState :=
  O.hNow _ rfl

/-! ## The sufficient head refill -/

theorem sc_ne_rt : specPtr (bwv SCb) ≠ specPtr (bwv RTb) := fun h => by
  have := congrArg UScalar.val (specPtr_inj h)
  rw [vSC, vRT] at this
  revert this
  norm_num

/-- **The head refill is sufficient** at every state the timestamp reaches from the witness. -/
theorem wit_hsuf (O : Wit2.OpaqueWA) {c0 : WitMsg} {mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    {σ1 : Fl4SpecA64.State Unit}
    (e : Fl4SpecA64.fl4UpdateTimestamp (Z := Unit) (witSAc c0 wNow mt sl uw) = ({((), σ1)}, False)) :
    Fl4SpecA64.fl4GetScRefillSufficient (Z := Unit) σ1.curSc σ1.consumedTime σ1 = ({(true, σ1)}, False) := by
  have eτ := Sched.fl4UpdateTimestamp_eqA (witSAc c0 wNow mt sl uw)
  rw [e] at eτ
  have h : σ1 = Fl4SpecA64.fl4TimestampState (Sched.rawNextA (witSAc c0 wNow mt sl uw).machineState)
      { witSAc c0 wNow mt sl uw with machineState := Sched.rawStateA (witSAc c0 wNow mt sl uw).machineState } :=
    (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst eτ))).2
  have hk : σ1.kheap (specPtr (bwv SCb)) = some (.schedContext (rootScA wNow sl) 0) := by
    rw [h]
    exact (Function.update_of_ne sc_ne_rt _ _).trans w1KA_sc
  have hcs : σ1.curSc = specPtr (bwv SCb) := by rw [h]; rfl
  have hu : σ1.consumedTime = 0 := by
    rw [h]
    show (witSAc c0 wNow mt sl uw).consumedTime + (wTick - wNow.bv) = 0
    show (0 : Fl4SpecA64.Ticks) + (wTick - wTick) = 0
    simp
  rw [hcs, hu, Sched.fl4GetScRefillSufficient_eqA hk (by simp [rootScA]) 0]
  have hmin := O.hag
  simp [Fl4SpecA64.fl4RefillSufficient, Fl4SpecA64.refillCapacity, Fl4SpecA64.refillHd, rootScA, hmin, hsl, Fl4SpecA64.the]

/-! ## The VSpace words are not the preemption point's -/

theorem wit_hvp {c0 : WitMsg} {r now mt sl : U64} {uw : U64 → U64} :
    ∀ b, VsR (bL.ksb (witSc c0 r now mt sl uw))
        (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r now mt sl uw ∪ w1Tb) b →
      Aligned b ∧ ¬ PPW bst (witSc c0 r now mt sl uw) b := by
  intro b hb
  have vW : (core.num.U64.wrapping_add (bL.ksb (witSc c0 r now mt sl uw)) layout.ks.WORK_UNITS).val = KBn + 40 := by
    have oW : layout.ks.WORK_UNITS.val = 40 := by simp [layout.ks.WORK_UNITS]
    rw [ksb2, wa_valm, kbv, oW]
    exact Nat.mod_eq_of_lt (by norm_num)
  have vN : ∀ o : U64, o.val = 48 ∨ o.val = 40 → o.val < 4288 →
      (bL.nodeA (witSc c0 r now mt sl uw) o).val = KBn + 223488 + o.val := by
    intro o _ ho
    have v := nodeV (r := r) (now := now) (mt := mt) (sl := sl) (uw := uw) (c := 0#u64) (o := o) (by simp) ho
    show (bL.nodeAt (witSc c0 r now mt sl uw) (bL.cpu (witSc c0 r now mt sl uw)) o).val = _
    rw [cpu2, nodeAt21, v]
    simp
  have vT := vN layout.node.CUR_TIME (Or.inl (by simp [layout.node.CUR_TIME])) (by simp [layout.node.CUR_TIME])
  have vC := vN layout.node.CONSUMED (Or.inr (by simp [layout.node.CONSUMED])) (by simp [layout.node.CONSUMED])
  have oT : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]
  have oC : layout.node.CONSUMED.val = 40 := by simp [layout.node.CONSUMED]
  rw [oT] at vT
  rw [oC] at vC
  have npp : ∀ x : U64, x.val ≠ KBn + 40 → x.val ≠ KBn + 223488 + 48 → x.val ≠ KBn + 223488 + 40 →
      ¬ PPW bst (witSc c0 r now mt sl uw) x := by
    rintro x h1 h2 h3 (e | e | e)
    · exact h1 (e ▸ vW)
    · exact h2 (e ▸ vT)
    · exact h3 (e ▸ vC)
  rcases hb with ⟨p, hp, o, ho, h8, e⟩ | ⟨o, h1, h2, h8, e⟩
  · have pv : p.val = PLb ∨ p.val = VSb ∨ p.val = L1b ∨ p.val = L2b ∨ p.val = L3b := by
      rcases hp with hp | hp
      · exact Or.inl (by rw [Fl4ProofsA64.P2.BootEpB.w1_pp lay1 hp, vPL])
      · rcases hp with h | h | h | h <;> simp [h]
    have bv : b.val = p.val + o.val := by
      rw [e, wa_valm]
      exact Nat.mod_eq_of_lt (by rcases pv with h | h | h | h | h <;> omega)
    refine ⟨?_, npp b ?_ ?_ ?_⟩
    · show b.val % 8 = 0
      rw [bv]; rcases pv with h | h | h | h | h <;> omega
    all_goals (rw [bv]; rcases pv with h | h | h | h | h <;> omega)
  · have bv : b.val = KBn + o.val := by
      rw [e, wa_valm, ksb2, kbv]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, npp b ?_ ?_ ?_⟩
    · show b.val % 8 = 0
      rw [bv]; omega
    all_goals (rw [bv]; omega)

/-! ## The entry record at the witness -/

/-- **The budget prefix is the identity at the witness.** -/
theorem wit_budget_id (O : Wit2.OpaqueWA) {c0 : WitMsg} {r mt sl : U64} {uw : U64 → U64} (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (a : WA) (ha : Wit2.WClock a (witSAc c0 wNow mt sl uw).machineState) :
    ∃ a1, syscall.budget_ok bst AR1 (witSc c0 r wNow mt sl uw) a = ok (true, witSc c0 r wNow mt sl uw, a1) ∧
      sched.update_timestamp bst AR1 (witSc c0 r wNow mt sl uw) a = ok (witSc c0 r wNow mt sl uw, a1) := by
  have J : JSyscallA bst (fun _ _ => True) witZA (KtH (w1H KB IB 1) {bwv KTb}) (w1OS KB IB 1) w1U (w1H KB IB 1).scs
      (Fl4ProofsA64.P2.BootEpB.w1Pp KB IB 1 r wNow mt sl uw) w1Tb w1Lv (IB : U64).val ((IB : U64).val + 1 * 8192)
      ∅ ∅ ∅ w1BfA (fun _ => []) (w1SchedScCoreA IB) Fl4SpecA64.fl4A64Platform.numNodes (J5A bst)
      (J7A bst (J7R2A bst AR1 Wit2.ar1_plat.ipa)) (witSc c0 r wNow mt sl uw) a (witSAc c0 wNow mt sl uw) (w1MA IB 1) := by
    rw [O.nodes]
    exact wit_syscallA (fun _ _ => True) Wit2.witArA (a := a) r wNow mt sl uw Wit2.ar1_plat.ipa trivial O.nodes hsl hr
  exact J.budgetOkIdA (AR' := fun _ _ => True) wit_hvp Wit2.ar1_now ha O.nd wit_counterStep (wit_hNow O)
    (WP.spec_mono (Fl4ProofsA64.P0.sched.update_timestamp.p0 bst AR1 _ a bstTotal Wit2.ar1_total) fun _ _ => trivial)
    (Wit2.ar1_fl4MinBudget O) ((J.sr.sch.time).symm.trans rfl) (fun _ e => wit_hsuf O hsl e) (fun b => bwr_self _ b)

end

end Fl4ProofsA64.P3.Wit
