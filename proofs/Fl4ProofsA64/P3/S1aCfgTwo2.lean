import Fl4ProofsA64.P3.S1aCfgTwo

/-!
P3 (aarch64, W36 slot 4): **the closed two-step run: Retype a Scheduling Context, then `SchedControl_ConfigureFlags` on it** (`cfg_two_step`) — the minimum delivery of the W36 main line (steps 1 → 2).

Step 1 (`utRetype_run_sc` / `ut_postSc`, S1): `Untyped_Retype` of the RAM Untyped (root slot 53) into a Scheduling Context of size `2^7`, new cap in root slot `1000`; `g'` the new quantities, `y` the exit state.
User step (generic: `S1aRunUser`): the root thread writes `IPb + 976 := 1000` (the extra cap's cptr), `IPb + 40 := 0` (flags) and its registers `CAP = 16`, `MSG_INFO = 147589` (label 36), `X2 = X3 = 20` (budget = period = 20 µs), `X4 = X5 = 0`; `cfgS4 20 y` is the state after it.
Step 2 (`rc_cfg_step`, `S1aStepAny.schedCtl`): `SchedControl_ConfigureFlags` of the new SC: round-robin, no thread, `flags = 0`.
Conclusion: one `S1aRunG` from the Retype witness to the exit state `y2`, `S1aExitState` at `y2`, and for the new SC `UTb`: `rperiod = 0`, `rmax = 2`, head 0 / tail 1, refill 0 = `(wNow, 20000)`, refill 1 = `(wNow, 0)`, `CORE = 0`, `BADGE = 0`, `SPORADIC = 0`, `scTcb = 0`; it is in the chain's active set.

**The conclusion contains every conjunct of `utRetype_run_sc` (`number := SysSend`) unchanged**, then the second step's. Which conjunct pins which existential:
`Pp` is **not pinned** (it is the chain's `Pp` set, an existential of the Retype witness; nothing here constrains it, and nothing needs it to be pinned); `H'`, `OS1`, `q`, `aligned`, `nt`, `us`, `win`, `g'`: by `g' = { utG … with H := H', OS := s1aRtSlots OS1 … , Hr := HvRt … q, U := rtUserSet … }`
together with `nt.val = 5`, `us.val = 7`, `aligned = bwv UTb`, `win.val = 1`, `(utG …).H UTb = none`, `g'.H UTb = some (.sc 7)`, `∀ x ≠ UTb, g'.H x = (utG …).H x` (the heap is the witness heap plus the new SC), `g'.OS = w1OS KB IB 1` and the decode equation `untyped.decode … = ok (.Ok (), q, a2)` (which pins `q`, hence `g'.Hr`);
`res`, `s'`, `a'`: by `syscall … SU a SysSend false = ok (res, s', a')` (and `a1` by `budget_ok … = ok (true, SU, a1)`, `a2` by the decode equation); `y2`, `a4`: by the second syscall equation `syscall … (cfgS4 20 s') a SysSend false = ok (false, y2, a4)`, where `cfgS4 20 s'` writes explicitly the two buffer words and the six registers of the user step (`usrBuf`, `usrReg`);
the run by `S1aRunG … SU g' y2`; **`Ub` (the chain's user-frame set at `y2`) is not pinned** (existential inside the chain, as in `S1aExitState`); `Ac` is pinned by `S1aChainD … Ac …`; `bwv UTb ∈ Ac` is **not an independent fact**: it is equivalent to `refill_max ≠ 0` of the new SC (the chain's `act` field), which is the `rmax = 2` conjunct.
**The second entry runs from the first entry's initial arch state `a`, not from the state `a'` the first entry returned.** `AR1.now` (`P3/A64Wit2ArchA.lean:64`) reads `Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1)` and bumps `timeState`; from `a'` it reads the *second* raw sample, and `OpaqueWA` knows the oracle only as monotone
(`hC`, `A64Wit2ArchA.lean:155`), so the second sample is `≥ wNow`, not `= wNow`: `ClockStill` at `a'` would need a new [P] premise "the raw oracle is constant" (the witness world has it, `OpaqueWA`'s docstring says so, but it is not a field). At `a` the read is `wTick = wNow` (`WClock a`, `wit_rawNext`), so `ClockStill AR1 a (rcPre (cfgS4 20 y) RT)` is proved here (`clk`), not assumed.
Premises: [P] `OpaqueWA`; [W] `OpaqueUtWA`, `UtUw uw`; `MIN_BUDGET ≤ sl`; `specPtr r = armGlobalPtPtr`; `WClock` (as `utRetype_run_sc`). No [S], and no `ClockStill` hypothesis.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "HK" => KtH (w1H KB IB 1) {bwv KTb}
local notation "RT" => (bwv RTb)
local notation "UW1" => (bwv (IPb + 976))
local notation "UW5" => (bwv (IPb + 40))
local notation "SL16" => (bwv (RRb + 32 * 16))
local notation "SL1000" => (bwv (RRb + 32 * 1000))
local notation "SL53" => (bwv (RRb + 32 * 53))
local notation "wa" => core.num.U64.wrapping_add

variable {r mt sl : U64} {uw : U64 → U64}

set_option maxHeartbeats 16000000 in
/-- **Closed** (module docstring). The conclusion ends with the full run context at the exit (出口处的完整运行上下文):
`RunCtx` of the root thread at `y2`, from the config step (`rc_cfg_step`). -/
theorem cfg_two_step (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr) (Re bits : U64 → Nat) (n : U64) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : _) (s' : BS)
      (a' a1 a2 : WA),
      nt.val = 5 ∧ us.val = 7 ∧ aligned = bwv UTb ∧ win.val = 1 ∧
      (utG r mt sl uw Re bits Pp).H (bwv UTb) = none ∧ g'.H (bwv UTb) = some (.sc 7) ∧
      bwv UTb ∈ g'.H.scs ∧ g'.H.scBits (bwv UTb) = 7 ∧
      (∀ x, x ≠ bwv UTb → g'.H x = (utG r mt sl uw Re bits Pp).H x) ∧
      g' = { utG r mt sl uw Re bits Pp with
        H := H', OS := s1aRtSlots OS1 false nt us aligned win,
        Hr := HvRt bst (s1aRtSlots OS1 false nt us aligned win) q,
        U := rtUserSet w1U aligned nt us win } ∧
      untyped.decode bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a1 1#u64 6#u64 (bwv (RRb + 32 * 53))
        (.Untyped (bwv UTb) 20#u64 0#u64 false) (bwv IPb) witExtra = ok (.Ok (), q, a2) ∧
      capA bst q (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧ bwv (RRb + 32 * 1000) ∈ g'.OS ∧
      (∀ b : U64, Aligned b → (bwv UTb).val ≤ b.val → b.val < (bwv UTb).val + 2 ^ 7 → bL.mem q b = 0#u64) ∧
      syscall.budget_ok bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a = ok (true, witSuN 5#u64 7#u64 r wNow mt sl uw, a1) ∧
      syscall.syscall bst AR1 (witSuN 5#u64 7#u64 r wNow mt sl uw) a fl4_abi.syscall.SysSend false = ok (res, s', a') ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g' s' ∧
      S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty s' ∧
      (fl4_abi.syscall.SysSend = fl4_abi.syscall.SysSend →
        SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS s' witExtra (bwv (RRb + 32 * 53))) ∧
      g'.OS = w1OS KB IB 1 ∧ res = false ∧
      ∃ (y2 : BS) (a4 : WA),
          S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
            (utG r mt sl uw Re bits Pp) ((witSuN 5#u64 7#u64 r wNow mt sl uw)) g' y2 ∧
          syscall.syscall bst AR1 (cfgS4 20#u64 s') a fl4_abi.syscall.SysSend false = ok (false, y2, a4) ∧
          S1aExitState bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.U g'.Lv Re g'.bits (fun _ => 1) n
            (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g'.Ty y2 ∧
          (∃ (Ac Ub : Set U64), S1aChainD bst AR1 g'.H g'.Cs g'.OS g'.Vc g'.Uq Ub g'.Pt g'.Pp g'.Tb g'.Hr g'.Te {bwv KTb} g'.Lv Re g'.bits
            (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) Ac S2Q g'.Ty y2 ∧ bwv UTb ∈ Ac) ∧
          bL.rperiod y2 (bwv UTb) = 0#u64 ∧ bL.rmax y2 (bwv UTb) = 2#u64 ∧ bL.rhead y2 (bwv UTb) = 0#u64 ∧
          bL.rtail y2 (bwv UTb) = 1#u64 ∧
          bL.refill y2 (bwv UTb) 0#u64 = { time := wNow, amount := 20000#u64 } ∧
          bL.refill y2 (bwv UTb) 1#u64 = { time := wNow, amount := 0#u64 } ∧
          bL.mem y2 (scCoreA (bwv UTb)) = bwv 0 ∧ bL.mem y2 (wa (bwv UTb) layout.sc.BADGE) = 0#u64 ∧
          bL.mem y2 (wa (bwv UTb) layout.sc.SPORADIC) = 0#u64 ∧ bL.mem y2 (scTcbA (bwv UTb)) = 0#u64 ∧
          capA bst y2 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 ∧
          -- the two write sets (step 1 and step 2), for carrying boot words to `y2`
          WritesIn bst (witSuN 5#u64 7#u64 r wNow mt sl uw) s' (ScW (witSuN 5#u64 7#u64 r wNow mt sl uw)) ∧
          WritesIn bst (rcPre (cfgS4 20#u64 s') RT) y2 (fun b => (¬ Outside b (bwv UTb) 7 ∨ b = stA RT) ∨
            SchedResW (rcPre (cfgS4 20#u64 s') RT) b) ∧
          RunCtx bst g'.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y2 ∧
          -- the pool pages of the boot state
          Pp = PoolSet bst Set.univ (w1S KB IB 1 r wNow mt sl uw) := by
  obtain ⟨Pp, hPp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, five, us7, hal, hw1, absent, hker, hscs, hbits, hframe, hg,
    hdec, hcap1, hmem1, hzero, hbud, e, run, exit, hPl, hOS, -⟩ :=
    utRetype_run_sc_pp O OU U hsl hr Re bits n a ha fl4_abi.syscall.SysSend (Or.inr (Or.inl rfl))
  obtain ⟨a'p, y, esys, R, timeY, consY, rscY, look, winY, e3, capE, cap1000y, tcbSame, ky, cy, hWsc, -⟩ := ut_postSc O OU U hsl hr a ha
  have hyy := ok_inj_ff (e.symm.trans esys)
  simp only [Prod.mk.injEq] at hyy
  obtain ⟨hres, hs, ha'⟩ := hyy
  subst hs
  subst ha'
  have hPl' := hPl rfl
  have hOk : OSOK g'.H.tcbs g'.H.omega g'.H.frame (w1OS KB IB 1) := by rw [← hOS]; exact hPl'.os
  have absent' : (HK) (bwv UTb) = none := absent
  have teq : g'.H.tcbs = (HK).tcbs := by
    ext t
    show g'.H t = some .tcb ↔ (HK) t = some .tcb
    by_cases ht : t = bwv UTb
    · subst ht; rw [hker, absent']; simp
    · rw [hframe t ht]
  have hTP : TcbPlaced (HK).tcbs := by
    obtain ⟨⟨Ac, Ub, D⟩, -⟩ := exit
    obtain ⟨Q, Rq, q0⟩ := D.ch.blk.1
    rw [← teq]; exact q0.tcbs
  have cSU : bL.cpu ((witSuN 5#u64 7#u64 r wNow mt sl uw)) = 0#u64 := rfl
  have kSU : bL.ksb ((witSuN 5#u64 7#u64 r wNow mt sl uw)) = KB := rfl
  have nY : ∀ o, bL.nodeAt s' (bL.cpu s') o = bL.nodeAt ((witSuN 5#u64 7#u64 r wNow mt sl uw)) (bL.cpu ((witSuN 5#u64 7#u64 r wNow mt sl uw))) o := fun o => by
    rw [cy, cSU]; exact nodeAt_of_ksb (ky.trans kSU.symm) _ _
  have Y : CfgY s' wNow sl :=
    { R := R, tcbs := hTP, ky := ky, cy := cy, win := winY, rsc := rscY, cons := by rw [nY]; exact consY }
  have hT : TcbAddr RT := R.taddr
  have m16 : SL16 ∈ w1OS KB IB 1 := Or.inr ⟨16, by norm_num, bwv_val (n := RRb + 32 * 16) (by omega)⟩
  have m1000 : SL1000 ∈ w1OS KB IB 1 := Or.inr ⟨1000, by norm_num, bwv_val (n := RRb + 32 * 1000) (by omega)⟩
  have v16 : (SL16).val = RRb + 32 * 16 := bwv_val (by omega)
  have v1000 : (SL1000).val = RRb + 32 * 1000 := bwv_val (by omega)
  have v53 : (SL53).val = RRb + 32 * 53 := bwv_val (by omega)
  have cap16y : capA bst s' SL16 = .SchedControl (bwv 0) := by
    rw [capE SL16 m16 (fun h => by have := congrArg UScalar.val h; omega) (fun h => by have := congrArg UScalar.val h; omega)]
    exact wit_capSc16
  have M := cfg_msg (bud := 20#u64) (y := s') hT hOk cap16y cap1000y
  have G := cfg_tgt (bud := 20#u64) Y
  have R4 := cfg_runCtx4 (bud := 20#u64) Y
  -- the user step
  have ni : bL.idleW s' ≠ bL.curW s' := by rw [R.cur]; exact R.nidle
  have hUq' : g'.Uq = w1Ub := by rw [hg]
  have hCs : g'.Cs = bootCs 1 := by rw [hg]
  have hpIP : g'.H (bwv IPb) = some (.other 12) := by
    rw [hframe _ (fun h => by have := congrArg UScalar.val h; rw [vIP, vUT] at this; omega)]
    exact ipb_heap
  have hWb : ∀ b ∈ {b : U64 | ∃ p ∈ cfgBl, p.1 = b}, b = UW1 ∨ b = UW5 := fun b ⟨p, hp, e⟩ => by
    simp only [cfgBl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hWv : ∀ b ∈ {b : U64 | ∃ p ∈ cfgBl, p.1 = b}, b.val = IPb + 976 ∨ b.val = IPb + 40 := fun b hb =>
    (hWb b hb).imp (fun e => by rw [e]; exact vUW1) (fun e => by rw [e]; exact vUW5)
  have hW : ∀ b ∈ {b : U64 | ∃ p ∈ cfgBl, p.1 = b}, b ∈ g'.Uq ∧ FrBw g'.H g'.OS b ∧ FrCw bst g'.OS s' b := by
    have mrt2 : slotIdx RT 2#u64 ∈ g'.OS := by rw [hOS]; exact Or.inl (Or.inr ⟨2#u64, by simp, rfl⟩)
    refine hW_page (ptr := bwv IPb) (z := 12) (y := slotIdx RT 2#u64) (size := .Small) (rights := 3#u64) (x1 := false) (x2 := false)
      (x3 := 0#u64) (x4 := 0#u64) (bits := 12#u64) hPl'.heap hpIP (by norm_num) ?_ ?_ ?_ ?_ mrt2 R.ibcap ?_ ?_
    · intro b hb
      have hv := hWv b hb
      have ha' : Aligned b := by
        rcases hWb b hb with rfl | rfl
        · exact aUW1
        · exact aUW5
      rw [hUq']
      exact ⟨ha', Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · intro b hb
      rcases hWb b hb with rfl | rfl
      · exact aUW1
      · exact aUW5
    · intro b hb
      have hv := hWv b hb
      rw [vIP]; constructor <;> omega
    · intro b hb y' hy'
      rw [hOS] at hy'
      exact AW_osApart (cfgBl_AW hb) hy'
    · rfl
    · simp
  have w : WritesIn bst s' (usrBuf bst s' cfgBl) (fun b => b ∈ {b : U64 | ∃ p ∈ cfgBl, p.1 = b}) := usrBuf_writes cfg_bl_al s'
  have kOS : OSKeep bst g'.OS s' (usrBuf bst s' cfgBl) := by
    rw [hOS]
    exact OSKeep.ofApart hOk w (fun b hb y' hy' => AW_osApart (cfgBl_AW hb) hy')
  have hP : SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS (usrBuf bst s' cfgBl) witExtra SL53 :=
    SysPlace.keepO hPl' kOS w.1
  have u : UserRegs bst g'.H.tcbs (usrBuf bst s' cfgBl) (cfgS4 20#u64 s') := by
    rw [teq]; unfold cfgS4; exact usrReg_userRegs R.inT cfg_rl_lt _
  have uv : UserVcpu bst g'.Vc (cfgS4 20#u64 s') (cfgS4 20#u64 s') := UserVcpu.refl _
  -- the second entry
  have hcn : (bwv RRb).val + 32 * 8192 ≤ 2 ^ 64 := by rw [vRR]; norm_num
  have hcpu : bwv 0 ∈ g'.Cs := by
    rw [hCs]
    show (bwv 0).val < 1
    rw [bwv_val (n := 0) (by norm_num)]; norm_num
  have hszb : (7#u64 : U64).val = g'.H.scBits (bwv UTb) := by rw [hbits]; rfl
  have hc0 : bL.mem (rcPre (cfgS4 20#u64 s') RT) (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT) (bL.cpu (rcPre (cfgS4 20#u64 s') RT))
      layout.node.CONSUMED) = 0#u64 := G.cons
  obtain ⟨mr, hmr, -⟩ := spec_ex_rr (sporadic.refill_absolute_max.spec 7#u64)
  have vSC' : ∀ K : U64, K.val < 128 → (wa (bwv SCb) K).val = SCb + K.val := fun K hK => by
    rw [wadd_val (by rw [vSC]; omega), vSC]
  have hh : bL.mem (rcPre (cfgS4 20#u64 s') RT) (wa (bwv SCb) layout.sc.REFILL_HEAD) = 0#u64 := by
    have hk : (layout.sc.REFILL_HEAD).val = 80 := by simp [layout.sc.REFILL_HEAD]
    have v := vSC' layout.sc.REFILL_HEAD (by omega)
    have al : Aligned (wa (bwv SCb) layout.sc.REFILL_HEAD) := by unfold Aligned; omega
    rw [keep4 hT al (notAW (by omega) (by omega)), rscY _ (by omega) (by omega), hk]
    simp [rscW]
  have eaddr : wa (wa (wa (bwv SCb) layout.sc.REFILLS) (core.num.U64.wrapping_mul 0#u64 layout.sc.REFILL_SIZE)) 8#u64 =
      wa (bwv SCb) 104#u64 := by
    apply UScalar.eq_of_val_eq
    simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, layout.sc.REFILLS, layout.sc.REFILL_SIZE, vSC,
      U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits]
  have ha2 : bL.mem (rcPre (cfgS4 20#u64 s') RT) (wa (wa (wa (bwv SCb) layout.sc.REFILLS)
      (core.num.U64.wrapping_mul 0#u64 layout.sc.REFILL_SIZE)) 8#u64) = sl := by
    rw [eaddr]
    have v := vSC' 104#u64 (by simp)
    have al : Aligned (wa (bwv SCb) 104#u64) := by unfold Aligned; rw [v]; simp <;> omega
    rw [keep4 hT al (notAW (by rw [v]; simp <;> omega) (by rw [v]; simp <;> omega)), rscY _ (by simp) (by simp)]
    simp [rscW]
  have hle : (bL.mem (rcPre (cfgS4 20#u64 s') RT) (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT) (bL.cpu (rcPre (cfgS4 20#u64 s') RT))
      layout.node.CONSUMED)).val ≤ sl.val := by rw [hc0]; simp
  have hge2 : mb0.val ≤ sl.val - (bL.mem (rcPre (cfgS4 20#u64 s') RT) (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT)
      (bL.cpu (rcPre (cfgS4 20#u64 s') RT)) layout.node.CONSUMED)).val := by
    have h0 : (0#u64 : U64).val = 0 := rfl
    rw [hc0, h0, Nat.sub_zero]
    exact BitVec.le_def.1 hsl
  have teT : g'.H.tcbs = (HK).tcbs := teq
  refine ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, five, us7, hal, hw1, absent, hker, hscs, hbits, hframe, hg,
    hdec, hcap1, hmem1, hzero, hbud, e, run, exit, hPl, hOS, hres, ?_⟩
  have wnow : bL.mem (rcPre (cfgS4 20#u64 s') RT) (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT) (bL.cpu (rcPre (cfgS4 20#u64 s') RT))
      layout.node.CUR_TIME) = wNow := by
    have ho : (layout.node.CUR_TIME).val < 4288 := by simp [layout.node.CUR_TIME]
    rw [cfg_nodeRd Y _ ho (by simp [layout.node.CUR_TIME]), nY]
    exact timeY
  have hnow : AR1.now a = ok (wNow, { a with ms := Sched.rawStateA a.ms }) := by
    have h1 : Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1) = wTick := by
      have := wit_rawNext (c0 := WitMsg.retypeN 5#u64 7#u64) (mt := mt) (sl := sl) (uw := uw)
      unfold Sched.rawNextA at this
      rw [← ha] at this
      exact this
    show (ok ((⟨Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1)⟩ : U64), { a with ms := Sched.rawStateA a.ms }) :
      Result (U64 × WA)) = _
    rw [h1]; rfl
  have clk : ClockStill (st := bst) AR1 a (rcPre (cfgS4 20#u64 s') RT) := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    show AR1.now a = ok (bL.mem (rcPre (cfgS4 20#u64 s') RT) (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT)
      (bL.cpu (rcPre (cfgS4 20#u64 s') RT)) layout.node.CUR_TIME), _)
    rw [wnow]; exact hnow
  obtain ⟨y2, a4, step, hsys, Wr, R5, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, rc⟩ :=
    rc_cfg_step (Kt := {bwv KTb}) (Re := Re) (KLv := fun _ => 1) (n0 := n) (ia := (IB : U64).val) (ie := (IB : U64).val + 1 * 8192)
      (K := S2Q) (extra := witExtra) (slot := SL53) g' R4 hcn M G (Or.inl rfl) hcpu hszb clk
      (cfgArchOK O a (rcPre (cfgS4 20#u64 s') RT)) hh ha2 hle hge2 hmr
  have run2 := S1aRunG.next run ni hW w hP u uv (S1aStepG.same step)
  have E0 := S1aExitState.user exit ni hW w hP
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  have X := S1aStepG.exit Wit2.ar1_total E2 (S1aStepG.same step)
  have hk := kbv
  have hi := ibv
  have kOS2 : OSKeep bst (w1OS KB IB 1) (rcPre (cfgS4 20#u64 s') RT) y2 := by
    refine OSKeep.ofApart hOk Wr (fun b hb z hz => ?_)
    have nv : ∀ o : U64, o.val < 4288 → (bL.nodeAt (rcPre (cfgS4 20#u64 s') RT) (bL.cpu (rcPre (cfgS4 20#u64 s') RT)) o).val =
        KBn + 223488 + o.val := fun o ho => cfg_nodeV Y o ho
    have key : (UTb ≤ b.val ∧ b.val < UTb + 128) ∨ b.val = RTb + 3328 ∨ (KBn + 223488 ≤ b.val ∧ b.val < KBn + 223488 + 4288) := by
      rcases hb with (h | h) | h
      · left
        unfold Outside at h
        rw [vUT] at h
        norm_num at h
        omega
      · right; left
        rw [h, stA_eq, tcbWordVal hT _ (by simp)]; simp
      · right; right
        unfold SchedResW at h
        have nvA : ∀ o : U64, o.val < 4288 → (bL.nodeA (rcPre (cfgS4 20#u64 s') RT) o).val = KBn + 223488 + o.val :=
          fun o ho => nv o ho
        have a1 := nvA layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        have a2 := nvA layout.node.ARMED (by simp [layout.node.ARMED])
        have a3 := nvA layout.node.REPROGRAM (by simp [layout.node.REPROGRAM])
        have a4 := nvA layout.node.IPI_PENDING (by simp [layout.node.IPI_PENDING])
        have a5 := nvA layout.node.IPI_PENDING_HI (by simp [layout.node.IPI_PENDING_HI])
        have b1 : (layout.node.SCHED_ACTION).val < 4288 := by simp [layout.node.SCHED_ACTION]
        have b2 : (layout.node.ARMED).val < 4288 := by simp [layout.node.ARMED]
        have b3 : (layout.node.REPROGRAM).val < 4288 := by simp [layout.node.REPROGRAM]
        have b4 : (layout.node.IPI_PENDING).val < 4288 := by simp [layout.node.IPI_PENDING]
        have b5 : (layout.node.IPI_PENDING_HI).val < 4288 := by simp [layout.node.IPI_PENDING_HI]
        rcases h with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases w1OS_val lay1 hz with ⟨t, c, i, -, hc, et, hi', -, ex⟩ | ⟨i, hi', -, ex⟩ | ⟨i, hi', ex⟩ | ⟨j, hj, -, ex⟩ <;>
      (intro ⟨h1, h2⟩; omega)
  have capOK2 : capA bst y2 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 :=
    (kOS2.capA m1000).trans (((cfg_osKeep (bud := 20#u64) (y := s') hT hOk).capA m1000).trans cap1000y)
  rw [wnow] at r5 r6
  have hsp : (0#u64 &&& fl4_abi.consts.sc_flag.SPORADIC) = 0#u64 := UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp)
  rw [hsp] at r9
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := id X
  refine ⟨y2, a4, run2, hsys, X, ⟨Ac, Ub, D, S1aChainD.act_of_rmax D hscs (by rw [r2]; simp)⟩, r1, r2, r3, r4, r5, r6, r7, r8, ?_, r10, capOK2, hWsc, Wr, by rw [teT]; exact R5, hPp⟩
  simpa using r9

end

end Fl4ProofsA64.P3.Wit
