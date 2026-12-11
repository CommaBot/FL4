import Fl4ProofsA64.P3.S1aMainNx53
import Fl4ProofsA64.P3.S1aMainOldY2Run
import Fl4ProofsA64.P3.S1aMainRun3
import Fl4ProofsA64.P3.S1aActUtStep3
import Fl4ProofsA64.P3.S1aMainChain
import Fl4ProofsA64.P3.S1aMainInv3Boot
import Fl4ProofsA64.P3.S1aMainLayout3
import Fl4ProofsA64.P3.S1aMainOldUsr
import Fl4ProofsA64.P3.S1aMainTcbUsr
import Fl4ProofsA64.P3.S1aMainUsr
import Fl4ProofsA64.P3.S1aMainRtWin
import Fl4ProofsA64.P3.S1aMainBufOff
import Fl4ProofsA64.P1.S1aBootK

/-!
P3 (aarch64, W36 slot 4): **main-line step 3 on the boot parameters: the user step and the Retype of the new TCB** at `t = UTb + 4096`, from `MainOldY2Post`.

`main_run_3_of`: the run grows by one entry (`step3_leaf_g`) and `MainInv` holds at its exit. The facts at `y2` supplied by the sibling leaves are hypotheses here: the `RunCtx` (`R`), the caps of root slots `53` / `1001`
(`c53`, `c1001`), the CDT successor of slot `53` (`hnxW`, `hnx`) and `SysPlace` (`hSP`).
Premises: the hypotheses above, `MIN_BUDGET ≤ sl`, `WClock` (`ClockStill` and `BudArchOK` of step 3 are proved inside). No [S]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "SL53" => (bwv (RRb + 32 * 53))
local notation "wa" => core.num.U64.wrapping_add

theorem vTT : (TT).val = UTb + 4096 := bwv_val (by norm_num)

theorem tt_align : (TT).val % 4096 = 0 := by rw [vTT]

/-- **`CfgTwoPost`'s exit heap is the boot heap but the new SC; its TCB set is the boot one.** -/
theorem main_align : untyped.align_up (core.num.U64.wrapping_add (bwv UTb) 128#u64) 12#u64 = ok TT := by
  have e12 : (1#u64 <<< (12#u64 &&& 63#u64) : Result U64) = ok 4096#u64 := by rfl
  unfold untyped.align_up
  simp only [lift, bind_ok]
  rw [e12]
  simp only [bind_ok]
  rfl

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **`ensure_no_children` reads only slot words**: equal under `OSKeep`, when the CDT successor is a slot. -/
theorem ensure_no_children_osKeep {OS : Set U64} {s s' : BS} {u : U64} (k : OSKeep bst OS s s') (hu : u ∈ OS)
    (hn : nxA bst s u ≠ 0#u64 → nxA bst s u ∈ OS) :
    cdt.ensure_no_children bst s' u = cdt.ensure_no_children bst s u := by
  rw [cdt.ensure_no_children, cdt.ensure_no_children, next_eq, next_eq]
  have e : NxA bst s' u = NxA bst s u := by unfold NxA; rw [(k u hu).2.2.2]
  rw [e]
  simp only [bind_ok]
  by_cases h0 : NxA bst s u = 0#u64
  · simp [obj.Slot.is_null, h0]
  · obtain ⟨a0, a8, a16, a24⟩ := k u hu
    obtain ⟨b0, b8, b16, b24⟩ := k _ (hn h0)
    have e24 : ∀ x : U64, core.num.U64.wrapping_add x layout.cte.NEXT = wa x 24#u64 := fun x => by
      rw [show layout.cte.NEXT = 24#u64 from UScalar.eq_of_val_eq (by simp [layout.cte.NEXT])]
    have nwu : obj.Slot.next_word bst u s' = obj.Slot.next_word bst u s := by
      unfold obj.Slot.next_word
      simp only [lift, bind_ok, LawfulStore.read_eq, e24, a24]
    have nwn : obj.Slot.next_word bst (NxA bst s u) s' = obj.Slot.next_word bst (NxA bst s u) s := by
      unfold obj.Slot.next_word
      simp only [lift, bind_ok, LawfulStore.read_eq, e24]
      exact congrArg ok b24
    have rpu : bst.read_pair s' u = bst.read_pair s u := by
      rw [LawfulStore.read_pair_eq, LawfulStore.read_pair_eq, a0, a8]
    have rpn : bst.read_pair s' (NxA bst s u) = bst.read_pair s (NxA bst s u) := by
      rw [LawfulStore.read_pair_eq, LawfulStore.read_pair_eq]
      exact congrArg₂ (fun x y => ok (x, y)) b0 b8
    have hp : cdt.is_mdb_parent_of bst s' u (NxA bst s u) = cdt.is_mdb_parent_of bst s u (NxA bst s u) := by
      unfold cdt.is_mdb_parent_of obj.Slot.revocable obj.Slot.cap obj.Slot.first_badged
      simp only [nwu, nwn, rpu, rpn]
    rw [hp]

set_option maxHeartbeats 800000 in
/-- **Main-line step 3 on the boot parameters** (module docstring). -/
theorem main_run_3_of {Re bits : U64 → Nat} {n : U64} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    (P : MainOldY2Post r mt sl uw Re bits n a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4)
    (R : RunCtx bst g'.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y2)
    (c53 : capA bst y2 SL53 = .Untyped (bwv UTb) 20#u64 128#u64 false)
    (c1001 : capA bst y2 (bwv (RRb + 32 * 1001)) = .Null)
    (hnxW : nxA bst y2 SL53 = 0#u64 ∨ ((bwv RRb).val ≤ (nxA bst y2 SL53).val ∧ (nxA bst y2 SL53).val + 32 ≤ (bwv RRb).val + 2 ^ 18) ∨
      ∃ (u : U64) (i : Nat), g'.H u = some .tcb ∧ i < 7 ∧ (nxA bst y2 SL53).val = u.val + 32 * i)
    (hnx : nxA bst y2 SL53 ≠ 0#u64 → nxA bst y2 SL53 ∈ g'.OS)
    (hSP : SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS y2 (rcExtra (tcbExt (bwv RRb) mainCf)) SL53)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA),
      Step3PostG {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g' g3
        (rcExtra (tcbExt (bwv RRb) mainCf)) (tcbSrc (bwv RRb) mainCf) RT (bwv SCb) (bwv RRb) (bwv IPb) (bwv UTb) 128#u64 TT mainCf
        (usrS4 RT y2 tcbBl tcbRl) y3 a a5 q3 H3 a6 a7 ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g3 y3 ∧
      S1aExitState bst AR1 g3.H g3.Cs g3.OS g3.Vc g3.Uq g3.Pt g3.Pp g3.Tb g3.Hr g3.Te {bwv KTb} g3.U g3.Lv Re g3.bits (fun _ => 1) n
        (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g3.Ty y3 ∧
      MainInv g3.H (mainBootP TT sl) y3 ∧
      -- the CDT successor of the source slot is the new TCB's cap slot (`step3_nx53`)
      nxA bst y3 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1001#u64 := by
  obtain ⟨C, hOld, hk2, hc2, htcbs⟩ := P
  obtain ⟨-, -, -, -, -, hker, hscs, -, hframe, hg, -, -, -, -, -, -, -, -, -, hOS, -, run2, -, X, -⟩ := C
  have old2 := hOld TT
  have vT := vTT
  have hib := ibv
  have hkb := kbv
  have hsl53 : (SL53).val = RRb + 32 * 53 := bwv_val (by omega)
  have hUq : g'.Uq = w1Ub := by rw [hg]
  have hpIP : g'.H (bwv IPb) = some (.other 12) := by
    rw [hframe _ (fun h => by have := congrArg UScalar.val h; rw [vIP, vUT] at this; omega)]
    exact ipb_heap
  have hSPos := hSP.os
  have hOk : OSOK g'.H.tcbs g'.H.omega g'.H.frame (w1OS KB IB 1) := by rw [← hOS]; exact hSPos
  have hHP : HeapOK g'.H := hSP.heap
  have hT : TcbAddr RT := R.taddr
  have hTP : TcbPlaced g'.H.tcbs := by
    obtain ⟨Q, R0, h⟩ := sqi_of_exit X
    exact h.tcbs
  -- the user step
  have hUP : UsrPage g' y2 tcbBl := ipb_usrPage hpIP hOS hUq R.ibcap tcb_bl_al tcb_bl_page
  have hW := hUP.hW hHP
  have w : WritesIn bst y2 (usrBuf bst y2 tcbBl) (fun b => b ∈ {b : U64 | ∃ p ∈ tcbBl, p.1 = b}) := usrBuf_writes tcb_bl_al y2
  have ni : bL.idleW y2 ≠ bL.curW y2 := by rw [R.cur]; exact R.nidle
  have kOS : OSKeep bst g'.OS y2 (usrBuf bst y2 tcbBl) :=
    OSKeep.ofApart hSPos w (fun b hb z hz => by
      rw [hOS] at hz
      exact usrAW_osApart tcb_bl_page tcb_rl_lt (Or.inl hb) hz)
  have hP2 : SysPlace bst g'.H g'.Cs g'.H.frame g'.H.replies g'.H.ntfns g'.OS (usrBuf bst y2 tcbBl)
      (rcExtra (tcbExt (bwv RRb) mainCf)) SL53 := SysPlace.keepO hSP kOS w.1
  have u : UserRegs bst g'.H.tcbs (usrBuf bst y2 tcbBl) (usrS4 RT y2 tcbBl tcbRl) := by
    unfold usrS4; exact usrReg_userRegs R.inT tcb_rl_lt _
  have uv : UserVcpu bst g'.Vc (usrS4 RT y2 tcbBl tcbRl) (usrS4 RT y2 tcbBl tcbRl) := UserVcpu.refl _
  have hF : ∀ p ∈ tcbBl, ¬ RcFoot bst RT y2 p.1 := fun p hp h => by
    have o := bufOff_boot (t := TT) (sl := sl) (y := y2) (b := p.1) hk2 hc2 (by rw [vT]; omega) (tcb_bl_page p hp).1 (tcb_bl_page p hp).2
    rcases RcFoot.val hT h with ⟨K', hK', e⟩ | ⟨i, hi, e⟩
    · have := o.r; simp [mainBootP] at this; omega
    · exact o.node i hi e.symm
  have R4 : RunCtx bst g'.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (usrS4 RT y2 tcbBl tcbRl) :=
    (R.usrBuf tcb_bl_al hF).usrReg hTP tcb_rl_lt
  -- the state after the `FAULT_IP` write
  have wU : WritesIn bst y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (UsrAW tcbBl tcbRl RT) := usr_writes hT tcb_bl_al tcb_rl_lt y2
  have R1 : RunCtx bst g'.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) := R4.wrFip _
  have kA : OSKeep bst g'.OS y2 (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) :=
    OSKeep.ofApart hSPos wU (fun b hb z hz => by
      rw [hOS] at hz
      exact usrAW_osApart tcb_bl_page tcb_rl_lt hb hz)
  have hkx : bL.ksb (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = KB := wU.1.trans hk2
  have hcx : bL.cpu (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = 0#u64 := wU.2.1.trans hc2
  obtain ⟨M, MS, ID, IDS, KDT, KCD⟩ := layout3_boot (t := TT) (sl := sl) (y := rcPre (usrS4 RT y2 tcbBl tcbRl) RT)
    tt_align (by rw [vT]; omega) (by rw [vT]; norm_num) hkx hcx
  simp only [mainBootP] at M MS ID IDS KDT KCD
  -- slots
  have mSL : ∀ k : Nat, k < 8192 → bwv (RRb + 32 * k) ∈ g'.OS := fun k hk => by
    rw [hOS]; exact Or.inr ⟨k, hk, bwv_val (by have := kbv; omega)⟩
  have m53 : SL53 ∈ g'.OS := mSL 53 (by norm_num)
  have esrc : tcbSrc (bwv RRb) mainCf = SL53 := by
    show mainSlot (bwv RRb) 53#u64 = SL53
    apply UScalar.eq_of_val_eq
    rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR, hsl53]
    simp
  have eext : tcbExt (bwv RRb) mainCf = mainSlot (bwv RRb) 2#u64 := rfl
  have e2 : mainSlot (bwv RRb) 2#u64 = bwv (RRb + 32 * 2) := by
    apply UScalar.eq_of_val_eq
    rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR, bwv_val (by omega)]
    simp
  have edst : tcbDst (bwv RRb) mainCf = bwv (RRb + 32 * 1001) := by
    show mainSlot (bwv RRb) 1001#u64 = _
    apply UScalar.eq_of_val_eq
    rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR, bwv_val (by omega)]
    simp
  have c2 : capA bst y2 (mainSlot (bwv RRb) 2#u64) = .CNode (bwv RRb) 13#u64 51#u64 0#u64 := by
    simpa [mainBootP] using old2.slCn
  have m2 : mainSlot (bwv RRb) 2#u64 ∈ g'.OS := by rw [e2]; exact mSL 2 (by norm_num)
  -- the message words
  have Msg : TcbMsg (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) RT (bwv RRb) (bwv IPb) (bwv UTb) 128#u64 mainCf :=
    { cptr := tcb_regRd hT (by simp [tcbRl, mainCf])
      info := tcb_regRd hT (by simp [tcbRl])
      x2 := tcb_regRd hT (by simp [tcbRl])
      x3 := tcb_regRd hT (by simp [tcbRl])
      x4 := tcb_regRd hT (by simp [tcbRl])
      x5 := tcb_regRd hT (by simp [tcbRl])
      ibne := fun h => by have := congrArg UScalar.val h; rw [vIP] at this; norm_num at this
      w5 := (tcb_w hT).1
      w6 := (tcb_w hT).2.1
      w122 := (tcb_w hT).2.2
      capUT := by rw [esrc, kA.capA m53]; exact c53
      capCN := by rw [eext, kA.capA m2]; exact c2 }
  have c1000 : capA bst y2 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 := by
    have e : mainSlot (bwv RRb) 1000#u64 = bwv (RRb + 32 * 1000) := by
      apply UScalar.eq_of_val_eq
      rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR, bwv_val (by omega)]
      simp
    have := old2.slSc
    simpa [mainBootP, e] using this
  have child : ∀ v, cdt.ensure_no_children bst (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (tcbSrc (bwv RRb) mainCf) ≠
      ok (core.result.Result.Ok v) := by
    rw [esrc, ensure_no_children_osKeep kA m53 hnx]
    have hkey : RngKeyA (.SchedContext (bwv UTb) 7#u64) := by
      have h := physA_eq (.SchedContext (bwv UTb) 7#u64)
      simp only [objects.cap_is_physical] at h
      exact ⟨(okinj h).symm, rfl, rfl⟩
    have hptr : ptrA (.SchedContext (bwv UTb) 7#u64) = bwv UTb := ptrA_sc _ _
    refine child_of_exit X m53 c53 (mSL 1000 (by norm_num)) (by rw [c1000]; exact hkey) ?_ ?_
    · rw [c1000, hptr]
    · rw [c1000, hptr]
      show _ < _ + 2 ^ (20#u64 : U64).val
      norm_num
  have Tgt : TcbTgt (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bwv RRb) (bwv UTb) 128#u64 TT mainCf :=
    { child := child
      align := main_align
      lo := by rw [vUT, vT]; simp
      fits := by rw [vUT, vT]; show _ ≤ UTb + 2 ^ (20#u64 : U64).val; norm_num
      dest := by rw [edst, kA.capA (mSL 1001 (by norm_num))]; exact c1001
      win := rtWin_utb }
  -- the old part at the state before the step
  have ro : RegOff (mainBootP TT sl) y2 := by
    obtain ⟨M0, MS0, -, -, -, -⟩ := layout3_boot (t := TT) (sl := sl) (y := y2) tt_align (by rw [vT]; omega) (by rw [vT]; norm_num) hk2 hc2
    exact { cn := M0.cnR, sc := MS0.scR, node := M0.nR }
  have hbo : ∀ p ∈ tcbBl, BufOff (mainBootP TT sl) y2 p.1 := fun p hp =>
    bufOff_boot (t := TT) (sl := sl) (y := y2) (b := p.1) hk2 hc2 (by rw [vT]; omega) (tcb_bl_page p hp).1 (tcb_bl_page p hp).2
  have hWpin : ∀ b, Aligned b → UsrAW tcbBl tcbRl (mainBootP TT sl).r b → ¬ MainPinOld (mainBootP TT sl) y2 b := by
    intro b _ hu
    obtain ⟨M0, -, ID0, -, KDT0, KCD0⟩ := layout3_boot (t := TT) (sl := sl) (y := y2) tt_align (by rw [vT]; omega) (by rw [vT]; norm_num) hk2 hc2
    have hr : (mainBootP TT sl).r = RT := rfl
    rw [hr] at hu
    have R : BufOff (mainBootP TT sl) y2 b ∨ ((RT).val + 256 ≤ b.val ∧ b.val < (RT).val + 552) := by
      rcases hu with ⟨p, hp, e⟩ | ⟨p, hp, e⟩ | e
      · exact Or.inl (e ▸ hbo p hp)
      · have h37 := tcb_rl_lt p hp
        have h1 := Endp.regA_val hT (i := p.1) h37
        have h2 := congrArg UScalar.val e
        generalize (RT).val = rv at h1 h2 ⊢
        exact Or.inr ⟨by omega, by omega⟩
      · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        have h1 := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
        have h2 := congrArg UScalar.val e
        generalize (RT).val = rv at h1 h2 ⊢
        exact Or.inr ⟨by omega, by omega⟩
    have scR := ro.sc
    have cnR := ro.cn
    have rscR := M0.scR
    have idR := ID0.ir
    have hnode : ∀ o : U64, o.val < 4288 → b = bL.nodeAt y2 (bL.cpu y2) o → False := fun o ho e => by
      rcases R with h | ⟨h1, h2⟩
      · exact h.node o ho e.symm
      · have h3 := M0.nR o ho
        rw [← e] at h3
        have hr' : (mainBootP TT sl).r = RT := rfl
        rw [hr'] at h3
        generalize (RT).val = rv at h1 h2 h3
        omega
    rintro (⟨h1, h2, -⟩ | h | h | h | h | h | h | h | h | h | h)
    · rcases R with h | ⟨r1, r2⟩
      · have := h.sc; omega
      · simp only [mainBootP] at h1 h2 scR; omega
    · rcases R with h' | ⟨r1, r2⟩
      · have := h'.rsc; omega
      · simp only [mainBootP] at h rscR; omega
    · rcases R with h' | ⟨r1, r2⟩
      · have := h'.r; omega
      · simp only [mainBootP] at h; omega
    · rcases R with h' | ⟨r1, r2⟩
      · have := h'.r; omega
      · simp only [mainBootP] at h; omega
    · rcases R with h' | ⟨r1, r2⟩
      · have := h'.r; omega
      · simp only [mainBootP] at h; omega
    · rcases R with h' | ⟨r1, r2⟩
      · have := h'.idl; omega
      · simp only [mainBootP] at h idR; omega
    · obtain ⟨k, hk, e⟩ := h
      have hk' : k ≤ 1000 := by omega
      rcases R with h' | ⟨r1, r2⟩
      · have := h'.cn; simp only [mainBootP] at e this; omega
      · simp only [mainBootP] at e cnR; omega
    · exact hnode _ (by simp [layout.node.CONSUMED]) h
    · exact hnode _ (by simp [layout.node.CUR_TIME]) h
    · exact hnode _ (by simp [layout.node.IDLE_SC]) h
    · rcases h with h | h
      · rcases R with h' | ⟨r1, r2⟩
        · exact h'.dt h
        · have := KDT0.kr; rw [← h] at this; simp only [mainBootP] at this; omega
      · rcases h with h | h
        · rcases R with h' | ⟨r1, r2⟩
          · exact h'.cd h
          · have := KCD0.kr; rw [← h] at this; simp only [mainBootP] at this; omega
        · rcases h with h | h | h
          · exact hnode _ (by simp [layout.node.IDLE_THREAD]) h
          all_goals
            rcases R with h' | ⟨r1, r2⟩
            · have := h'.r; omega
            · simp only [mainBootP] at h; omega
  have oldx : MainOld g'.H (mainBootP TT sl) (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) :=
    MainOld.usr (T := g'.H.tcbs) old2 hT tcb_bl_al tcb_rl_lt hWpin hbo ro R.placed (mainFit_boot TT sl)
  -- the clock, the budget, the context words
  have hcons : bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bL.nodeA (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) layout.node.CONSUMED) = 0#u64 :=
    oldx.consumed
  have hnow : AR1.now a = ok (wNow, { a with ms := Sched.rawStateA a.ms }) := by
    have h1 : Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1) = wTick := by
      have := wit_rawNext (c0 := WitMsg.retypeN 5#u64 7#u64) (mt := mt) (sl := sl) (uw := uw)
      unfold Sched.rawNextA at this
      rw [← ha] at this
      exact this
    show (ok ((⟨Fl4SpecA64.fl4RawCounterOracle (a.ms.timeState + 1)⟩ : U64), { a with ms := Sched.rawStateA a.ms }) :
      Result (U64 × WA)) = _
    rw [h1]; rfl
  have clk : ClockStill (st := bst) AR1 a (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bL.nodeAt (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)
        (bL.cpu (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)) layout.node.CUR_TIME) = wNow := oldx.curTime
    show AR1.now a = ok (bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bL.nodeAt (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)
      (bL.cpu (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)) layout.node.CUR_TIME), _)
    rw [e]; exact hnow
  have hbud : BudArchOK a (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (fun mb =>
      (bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bL.nodeA (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) layout.node.CONSUMED)).val ≤ sl.val ∧
        mb.val ≤ sl.val - (bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)
          (bL.nodeA (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) layout.node.CONSUMED)).val) := by
    intro a1x _ mb hmb
    have h := Wit2.ar1_minBudget a1x
    rw [hmb] at h
    simp only [WP.spec_ok] at h
    have h0 : (0#u64 : U64).val = 0 := rfl
    rw [hcons, h0, Nat.sub_zero]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [← h] at hsl
    exact BitVec.le_def.1 hsl
  have KT : KTab AR1 {bwv KTb} (fun _ => 1) := w1Ar_ktab _
  have SC3 : CurScRun (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) RT (bwv SCb) := by
    refine { sc0 := oldx.rsc0, rmax := ?_, maxne := ?_, maxal := ?_, cons := hcons }
    · show bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (maxA (bwv SCb)) ≠ 0#u64
      have e := oldx.rscMax
      simp only [mainBootP] at e
      rw [e]; exact oldx.rscMax0
    · intro e
      have h1 : (maxA (bwv SCb)).val = SCb + 72 := by
        unfold maxA
        rw [wadd_val (by rw [vSC]; simp [layout.sc.REFILL_MAX]), vSC]
        simp [layout.sc.REFILL_MAX]
      have h2 := congrArg UScalar.val e
      rw [h1, vStA tcbRT, vRT] at h2
      omega
    · show (maxA (bwv SCb)).val % 8 = 0
      unfold maxA
      rw [wadd_val (by rw [vSC]; simp [layout.sc.REFILL_MAX]), vSC]
      simp [layout.sc.REFILL_MAX]
  have hhd : bL.rhead (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (bwv SCb) = 0#u64 := oldx.rscHead
  have hraS : bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (raA (bwv SCb) 0#u64) = sl := oldx.rscRh.2
  -- the geometry
  have al53 : Aligned (wa SL53 24#u64) := by
    unfold Aligned
    rw [waL _ _ 24 (by simp) (by rw [hsl53]; norm_num), hsl53]
  have alst : Aligned (stA RT) := by
    unfold Aligned; rw [vStA tcbRT, vRT]
  have hnxx : nxA bst (bL.wr (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) mainCf) =
      nxA bst y2 SL53 := by
    rw [esrc]
    unfold nxA
    rw [bL.mem_wr_ne alst al53 (fun e => by
      rw [vStA tcbRT, vRT, waL _ _ 24 (by simp) (by rw [hsl53]; norm_num), hsl53] at e
      omega), (kA SL53 m53).2.2.2]
  have htcb2 : ∀ u : U64, g'.H u = some .tcb → u = bwv (IB : U64).val ∨ u = RT := fun u hu => htcbs u hu
  have Gm : TcbGeom (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) g'.H RT (bwv SCb) (bwv RRb) TT
      (nxA bst (bL.wr (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) mainCf)) := by
    refine
      { tc := hT, tt := M.tt, tct := by rw [vT, vRT]; omega, cnFit := M.cnFit, cnAl := by rw [vRR], cnc := M.cnR, cnt := M.cnT,
        cnsc := M.cnSc, scFit := M.scFit, scAl := by rw [vSC], sct := M.scT, cpu0 := hcx, nc := M.nR, nt := M.nT, nsc := M.nSc,
        ncn := M.nCn, ninj := ?_, tcbs := ?_, tcbSc := ?_, tcbN := ?_, nxOk := ?_ }
    · intro o o' ho ho' hne e
      have h1 := nodeAt_val R1.placed ho
      have h2 := nodeAt_val R1.placed ho'
      rw [e] at h1
      exact hne (UScalar.eq_of_val_eq (by omega))
    · intro u hu
      rcases htcb2 u hu with rfl | rfl
      · exact ID.ti
      · exact hT
    · intro u hu
      rcases htcb2 u hu with rfl | rfl
      · have h3 := ID.isc
        generalize (bwv (IB : U64).val).val = iv at h3 ⊢
        generalize (bwv SCb).val = sv at h3 ⊢
        omega
      · have h3 := M.scR
        generalize (RT).val = rv at h3 ⊢
        generalize (bwv SCb).val = sv at h3 ⊢
        omega
    · intro u hu o ho
      rcases htcb2 u hu with rfl | rfl
      · exact ID.nI o ho
      · exact M.nR o ho
    · rw [hnxx]
      exact hnxW
  have dom0 : bL.mem (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (wa (bL.ksb (rcPre (usrS4 RT y2 tcbBl tcbRl) RT)) 8#u64) = 0#u64 := by
    have hc8 : layout.ks.CUR_DOMAIN = 8#u64 := UScalar.eq_of_val_eq (by simp)
    have := oldx.curDom
    rwa [hc8] at this
  -- the entry
  have E0 := S1aExitState.user X ni hW w hP2
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  rw [← esrc] at E2
  obtain ⟨g3, y3, a5, q3, H3, a6, a7, post⟩ := step3_leaf_g {bwv KTb} Re (fun _ => 1) n (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    E2 R4 rfl (by rw [vRR]; norm_num) Msg Tgt clk hhd hraS hbud KT SC3 Gm rfl rfl dom0
  have post' := post
  obtain ⟨⟨k, hsys, hwr, hR, hp3⟩, -, -, -⟩ := post'
  have hu' := u
  have run3 := S1aRunG.next run2 ni hW w (by rw [← esrc] at hP2; exact hP2) hu' uv k
  have exit3 := S1aStepG.exit Wit2.ar1_total E2 k
  -- the invariant
  have hk3 : bL.ksb y3 = KB := hwr.1.trans hkx
  have hc3 : bL.cpu y3 = 0#u64 := hwr.2.1.trans hcx
  obtain ⟨M3, MS3, ID3, IDS3, KDT3, KCD3⟩ := layout3_boot (t := TT) (sl := sl) (y := y3) tt_align (by rw [vT]; omega) (by rw [vT]; norm_num) hk3 hc3
  have hfresh : ∀ q ∈ g'.H.scs, q ≠ (mainBootP TT sl).t := by
    intro q hq e
    obtain ⟨z, hz⟩ := hq
    have e' : q = TT := e
    subst e'
    have n1 : TT ≠ bwv UTb := fun h => by have := congrArg UScalar.val h; rw [vT, vUT] at this; omega
    have n2 : TT ∉ ({bwv KTb} : Set U64) := fun h => by
      have := congrArg UScalar.val (Set.mem_singleton_iff.1 h); rw [vT, vKT] at this; omega
    have e1 : g'.H TT = (w1H KB IB 1) TT := by
      rw [hframe TT n1]
      exact Heap.add_of_not (H := w1H KB IB 1) (N := (· ∈ ({bwv KTb} : Set U64))) (kd := .other 12) (q := TT) n2
    have hs : TT ∈ (w1H KB IB 1).scs := ⟨z, by rw [← e1]; exact hz⟩
    rcases w1H_scs lay1 hs with ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨c, hc, hv, -⟩ := memS lay1.w0 h
      have c0 : c = 0 := by omega
      rw [vT, c0, ibv] at hv
      omega
    · rw [vT] at h
      omega
  have hk4 : bL.ksb (usrS4 RT y2 tcbBl tcbRl) = KB := by
    have : bL.ksb (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = bL.ksb (usrS4 RT y2 tcbBl tcbRl) := LawfulStore.ksb_wr ..
    exact this.symm.trans hkx
  have hc4 : bL.cpu (usrS4 RT y2 tcbBl tcbRl) = 0#u64 := by
    have : bL.cpu (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) = bL.cpu (usrS4 RT y2 tcbBl tcbRl) := LawfulStore.cpu_wr ..
    exact this.symm.trans hcx
  have inv := main_inv_3 (p := mainBootP TT sl) (g1 := g') (mainBoot_atExit3 TT sl)
    (W3Geo.of_post3 (t := TT) (sl := sl) rfl rfl rfl hp3 (by simp) hk4 hc4) (mainFit_boot TT sl) R1.placed oldx hwr hp3
    (fun x hx => htcb2 x hx) hfresh (fun h => by
      show nxA bst (bL.wr (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) mainCf) ∈ _
      rw [← hOS]
      change nxA bst (bL.wr (rcPre (usrS4 RT y2 tcbBl tcbRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) mainCf) ≠ 0#u64 at h
      rw [hnxx] at h ⊢
      exact hnx h) M3 MS3 ID3 IDS3 KDT3 KCD3
  have nx53 := step3_nx53 E2 R4 (by rw [vRR]; norm_num) Msg Tgt clk hhd hraS hbud KT SC3 Gm rfl rfl dom0 post
  have eSrc : ∀ cn : U64, tcbSrc cn mainCf = mainSlot cn 53#u64 := fun _ => rfl
  have eDst : ∀ cn : U64, tcbDst cn mainCf = mainSlot cn 1001#u64 := fun _ => rfl
  rw [eSrc, eDst] at nx53
  exact ⟨g3, y3, a5, q3, H3, a6, a7, post, run3, exit3, inv, nx53⟩

end

end Fl4ProofsA64.P3.Wit
