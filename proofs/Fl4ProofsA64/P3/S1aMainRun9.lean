import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aMainEpGeom
import Fl4ProofsA64.P3.S1aMainEpUsr
import Fl4ProofsA64.P3.S1aMainUsrApart
import Fl4ProofsA64.P3.S1aMainRun3Y2
import Fl4ProofsA64.P3.S1aMainRtWin

/-!
P3 (aarch64, W36, c3): **main-line step 9 assembled on `MainRun8Post`** (`main_run_9_step`): the user step, `Untyped_Retype` of an Endpoint into root slot `1002`, one step of the run.

Premises: `MainRun8Post` (the conjuncts S4's `main_run_8` is to prove; not yet proved), `MIN_BUDGET ≤ sl`, `WClock`. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))
local notation "EP" => (bwv (UTb + 8192))
local notation "SL53" => (bwv (RRb + 32 * 53))

variable {r mt sl : U64} {uw : U64 → U64}

local notation "SU" => witSuN 5#u64 7#u64 r wNow mt sl uw

/-- **The configuration of step 9**: source slot `53`, destination `1002`, root CNode cap slot `2`, `2^20` source. -/
abbrev epCf : Tcb3Cfg where
  k := 53#u64
  d := 1002#u64
  x := 2#u64
  sb := 20#u64
  klt := by simp
  dlt := by simp
  xlt := by simp

theorem ep_align : untyped.align_up (wa (bwv UTb) 8192#u64) 4#u64 = ok EP := by
  have e4 : (1#u64 <<< (4#u64 &&& 63#u64) : Result U64) = ok 16#u64 := by rfl
  unfold untyped.align_up
  simp only [lift, bind_ok]
  rw [e4]
  simp only [bind_ok]
  rfl

/-- **A word off the regions `MainOld` pins is no pinned word** (the root thread's three pinned words excepted by value). -/
theorem notPinOld_of {p : MainP} {y : BS} {b : U64}
    (hr : b.val ≠ p.r.val + 3440 ∧ b.val ≠ p.r.val + 3448 ∧ b.val ≠ p.r.val + 3520)
    (hsc : b.val < p.sc.val ∨ p.sc.val + 128 ≤ b.val) (hrsc : b.val < p.rsc.val ∨ p.rsc.val + 128 ≤ b.val)
    (hidl : b.val < p.idl.val ∨ p.idl.val + 4096 ≤ b.val) (hcn : b.val < p.cn.val ∨ p.cn.val + 2 ^ 18 ≤ b.val)
    (hnode : ∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ b)
    (hdt : b ≠ wa (bL.ksb y) layout.ks.DOMAIN_TIME) (hcd : b ≠ wa (bL.ksb y) layout.ks.CUR_DOMAIN) :
    ¬ MainPinOld p y b := by
  have nd : ∀ o : U64, o.val < 4288 → b ≠ bL.nodeA y o := fun o ho e => hnode o ho e.symm
  rintro (⟨h1, h2, -⟩ | h | h | h | h | h | h | h | h | h | h | h | h)
  · omega
  · omega
  · exact hr.1 h
  · exact hr.2.1 h
  · exact hr.2.2 h
  · omega
  · obtain ⟨k, hk, e⟩ := h
    have : k ≤ 1000 := by omega
    omega
  · exact nd _ (by simp [layout.node.CONSUMED]) h
  · exact nd _ (by simp [layout.node.CUR_TIME]) h
  · exact nd _ (by simp [layout.node.IDLE_SC]) h
  · exact hdt h
  · exact hcd h
  · exact nd _ (by simp [layout.node.IDLE_THREAD]) h

/-- **Step 9 as a step of the run, from the exit of entry 8** (module docstring). -/
theorem main_run_9_step {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {y4 y5 z y y8 : BS}
    (P : MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (g9 : S1aG BS) (y9 : BS) (a9 : WA),
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) SU g9 y9 ∧
      S1aExitState bst AR1 g9.H g9.Cs g9.OS g9.Vc g9.Uq g9.Pt g9.Pp g9.Tb g9.Hr g9.Te {bwv KTb} g9.U g9.Lv Re g9.bits (fun _ => 1)
        Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g9.Ty y9 ∧
      S1aStepG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (rcExtra (tcbExt (bwv RRb) epCf)) (tcbSrc (bwv RRb) epCf) g3 (usrS4 RT y8 epBl epRl) g9 y9 ∧
      syscall.syscall bst AR1 (usrS4 RT y8 epBl epRl) a fl4_abi.syscall.SysSend false = ok (false, y9, a9) ∧
      RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y9 ∧
      SysPlace bst g9.H g9.Cs g9.H.frame g9.H.replies g9.H.ntfns g9.OS y9 (rcExtra (tcbExt (bwv RRb) epCf)) (tcbSrc (bwv RRb) epCf) ∧
      g9.H EP = some .ep ∧ g3.H EP = none ∧ (∀ x, x ≠ EP → g9.H x = g3.H x) := by
  obtain ⟨P7, run8, exit8, R8, -, -, -, hSP, M⟩ := P
  obtain ⟨Pold, S3, -⟩ := P7.1.1.1.1
  have hg : g3 = tcbG g' H3 q3 TT := S3.2.2.2
  have heap3 := S3.1.2.2.2.2.heap
  obtain ⟨hOS, hUq, hIP⟩ := usrFacts_y2 Pold
  have hkx : bL.ksb y8 = KB := M.ksb
  have hcx : bL.cpu y8 = 0#u64 := M.cpu0
  have vT := vTT
  have hib := ibv
  have hkb := kbv
  have vE : (EP).val = UTb + 8192 := bwv_val (by norm_num)
  have ht : UTb + 128 ≤ (TT).val := by rw [vT]; omega
  have R : RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y8 := R8
  have hT : TcbAddr RT := R.taddr
  have hTP : TcbPlaced g3.H.tcbs := by
    obtain ⟨Q, R0, h⟩ := sqi_of_exit exit8
    exact h.tcbs
  have hOS1 : ∀ z ∈ g3.OS, z ∈ w1OS KB IB 1 ∨ ((TT).val ≤ z.val ∧ z.val + 32 ≤ (TT).val + 4096) := fun z hz => by
    rw [hg] at hz
    exact (s1aRtSlots_tcb z hz).imp_left (fun h => hOS ▸ h)
  have hUq3 : g3.Uq = w1Ub := by rw [hg]; exact hUq
  have mOS : ∀ k : Nat, k < 8192 → bwv (RRb + 32 * k) ∈ g3.OS := fun k hk => by
    rw [hg]
    exact Or.inl (hOS ▸ (Or.inr ⟨k, hk, bwv_val (n := RRb + 32 * k) (by omega)⟩ : bwv (RRb + 32 * k) ∈ w1OS KB IB 1))
  have m53 := mOS 53 (by norm_num)
  have esrc : tcbSrc (bwv RRb) epCf = SL53 := by
    apply UScalar.eq_of_val_eq
    have h : tcbSrc (bwv RRb) epCf = mainSlot (bwv RRb) 53#u64 := rfl
    rw [h, mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR, bwv_val (n := RRb + 32 * 53) (by omega)]
    rfl
  have sl_eq : ∀ k : U64, k.val < 8192 → mainSlot (bwv RRb) k = bwv (RRb + 32 * k.val) := fun k hk => by
    apply UScalar.eq_of_val_eq
    rw [mainSlot_val (by rw [vRR]; omega) (by omega), vRR, bwv_val (by omega)]
  -- the user step
  have hUP : UsrPage g3 y8 epBl := by
    refine ⟨⟨bwv IPb, slotIdx RT 2#u64, .Small, 3#u64, false, false, 0#u64, 0#u64, 12#u64,
      ipbPage_step3 heap3.2.2 hIP ht, slot2_step3 hg hOS, R.ibcap, rfl, by simp, ?_⟩⟩
    intro p hp
    have hp' := ep_bl_page p hp
    refine ⟨?_, ep_bl_al p hp, ?_, ?_, ?_⟩
    · rw [hUq3]; exact ⟨ep_bl_al p hp, Or.inr (Or.inl ⟨hp'.1, by have := hp'.2; omega⟩)⟩
    · rw [vIP]; exact hp'.1
    · rw [vIP]; have := hp'.2; omega
    · intro z hz
      rcases hOS1 z hz with h | h
      · exact ipb_pageOsApart hp'.1 hp'.2 h
      · have := hp'.2
        omega
  have ap : ∀ b, UsrAW epBl epRl RT b → ∀ z ∈ g3.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
    intro b hb z hz
    rcases hOS1 z hz with h | h
    · exact usrAW_osApart ep_bl_page ep_rl_lt hb h
    · have := usrAW_below ep_bl_page ep_rl_lt hb
      omega
  have hHP : HeapOK g3.H := hSP.heap
  have hSPos := hSP.os
  have hW := hUP.hW hHP
  have w : WritesIn bst y8 (usrBuf bst y8 epBl) (fun b => b ∈ {b : U64 | ∃ p ∈ epBl, p.1 = b}) := usrBuf_writes ep_bl_al y8
  have ni : bL.idleW y8 ≠ bL.curW y8 := by rw [R.cur]; exact R.nidle
  have kOS : OSKeep bst g3.OS y8 (usrBuf bst y8 epBl) :=
    OSKeep.ofApart hSPos w (fun b hb z hz => ap b (Or.inl hb) z hz)
  have hP2 : SysPlace bst g3.H g3.Cs g3.H.frame g3.H.replies g3.H.ntfns g3.OS (usrBuf bst y8 epBl)
      (rcExtra (tcbExt (bwv RRb) epCf)) (tcbSrc (bwv RRb) epCf) := by
    rw [esrc]; exact SysPlace.keepO hSP kOS w.1
  have u : UserRegs bst g3.H.tcbs (usrBuf bst y8 epBl) (usrS4 RT y8 epBl epRl) := by
    unfold usrS4; exact usrReg_userRegs R.inT ep_rl_lt _
  have uv : UserVcpu bst g3.Vc (usrS4 RT y8 epBl epRl) (usrS4 RT y8 epBl epRl) := UserVcpu.refl _
  have hF : ∀ p ∈ epBl, ¬ RcFoot bst RT y8 p.1 := fun p hp h => by
    have o := bufOff_boot (t := TT) (sl := sl) (y := y8) (b := p.1) hkx hcx ht (ep_bl_page p hp).1 (ep_bl_page p hp).2
    rcases RcFoot.val hT h with ⟨K', hK', e⟩ | ⟨i, hi, e⟩
    · have := o.r; simp [mainBootP] at this; omega
    · exact o.node i hi e.symm
  have R4 : RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (usrS4 RT y8 epBl epRl) :=
    (R.usrBuf ep_bl_al hF).usrReg hTP ep_rl_lt
  have wU : WritesIn bst y8 (rcPre (usrS4 RT y8 epBl epRl) RT) (UsrAW epBl epRl RT) := usr_writes hT ep_bl_al ep_rl_lt y8
  have R1 : RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (rcPre (usrS4 RT y8 epBl epRl) RT) := R4.wrFip _
  have kA : OSKeep bst g3.OS y8 (rcPre (usrS4 RT y8 epBl epRl) RT) := OSKeep.ofApart hSPos wU ap
  -- the old part at the state before the step
  have ro : RegOff (mainP8 sl y5) y8 :=
    { cn := M.dRsc.cnR, sc := M.dSc.scR, node := M.dRsc.nR }
  have hbo : ∀ p ∈ epBl, BufOff (mainP8 sl y5) y8 p.1 := fun p hp => by
    have o := bufOff_boot (t := TT) (sl := sl) (y := y8) (b := p.1) hkx hcx ht (ep_bl_page p hp).1 (ep_bl_page p hp).2
    exact { r := o.r, t := o.t, idl := o.idl, sc := o.sc, rsc := o.rsc, cn := o.cn, node := o.node, dt := o.dt, cd := o.cd }
  obtain ⟨M0, -, ID0, -, KDT0, KCD0⟩ := layout3_boot (t := TT) (sl := sl) (y := y8) tt_align (by rw [vT]; omega) (by rw [vT]; norm_num) hkx hcx
  have hWpin : ∀ b, Aligned b → UsrAW epBl epRl (mainP8 sl y5).r b → ¬ MainPinOld (mainP8 sl y5) y8 b := by
    intro b _ hu
    have hu' : (∃ q ∈ epBl, q.1 = b) ∨ ((RT).val + 256 ≤ b.val ∧ b.val < (RT).val + 552) := by
      rcases hu with h | ⟨q, hq, e⟩ | e
      · exact Or.inl h
      · have h37 := ep_rl_lt q hq
        have h3 : b.val = (RT).val + 256 + 8 * q.1.val := by rw [e]; exact Endp.regA_val hT (i := q.1) h37
        generalize (RT).val = rv at h3 ⊢
        exact Or.inr ⟨by omega, by omega⟩
      · have h34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
        have h3 : b.val = (RT).val + 256 + 8 * layout.reg.FAULT_IP.val := by
          rw [e]; exact Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
        generalize (RT).val = rv at h3 ⊢
        exact Or.inr ⟨by omega, by omega⟩
    rcases hu' with ⟨q, hq, e⟩ | ⟨h1, h2⟩
    · have o := hbo q hq
      rw [e] at o
      exact notPinOld_of ⟨by have := o.r; omega, by have := o.r; omega, by have := o.r; omega⟩ o.sc o.rsc o.idl o.cn o.node o.dt o.cd
    · have g1 : (mainP8 sl y5).r.val + 256 ≤ b.val := h1
      have g2 : b.val < (mainP8 sl y5).r.val + 552 := h2
      have scR : (mainP8 sl y5).sc.val + 128 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).sc.val := M.dSc.scR
      have rscR : (mainP8 sl y5).rsc.val + 128 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).rsc.val := M.dRsc.scR
      have cnR : (mainP8 sl y5).cn.val + 2 ^ 18 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).cn.val := M.dRsc.cnR
      have idR : (mainP8 sl y5).idl.val + 4096 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).idl.val := ID0.ir
      refine notPinOld_of ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)
        (fun o ho e => by
          have h3 : (bL.nodeAt y8 (bL.cpu y8) o).val < (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (bL.nodeAt y8 (bL.cpu y8) o).val :=
            M.dRsc.nR o ho
          rw [e] at h3
          omega)
        (fun e => by
          have h3 : (wa (bL.ksb y8) layout.ks.DOMAIN_TIME).val < (mainP8 sl y5).r.val ∨
              (mainP8 sl y5).r.val + 4096 ≤ (wa (bL.ksb y8) layout.ks.DOMAIN_TIME).val := M.ksDT.kr
          rw [← e] at h3
          omega)
        (fun e => by
          have h3 : (wa (bL.ksb y8) layout.ks.CUR_DOMAIN).val < (mainP8 sl y5).r.val ∨
              (mainP8 sl y5).r.val + 4096 ≤ (wa (bL.ksb y8) layout.ks.CUR_DOMAIN).val := M.ksCD.kr
          rw [← e] at h3
          omega)
  have oldx : MainOld g3.H (mainP8 sl y5) (rcPre (usrS4 RT y8 epBl epRl) RT) :=
    MainOld.usr (T := g3.H.tcbs) M.old hT ep_bl_al ep_rl_lt hWpin hbo ro R.placed
      { tr := (mainFit_boot TT sl).tr, ti := (mainFit_boot TT sl).ti, scFit := (mainFit_boot TT sl).scFit,
        rscFit := (mainFit_boot TT sl).rscFit, cnFit := (mainFit_boot TT sl).cnFit }
  -- message, target, clock, budget
  have e53 : mainSlot (bwv RRb) 53#u64 = SL53 := sl_eq 53#u64 (by simp)
  have e1001 : mainSlot (bwv RRb) 1001#u64 = bwv (RRb + 32 * 1001) := sl_eq 1001#u64 (by simp)
  have e1000 : mainSlot (bwv RRb) 1000#u64 = bwv (RRb + 32 * 1000) := sl_eq 1000#u64 (by simp)
  have e1002 : tcbDst (bwv RRb) epCf = bwv (RRb + 32 * 1002) := sl_eq 1002#u64 (by simp)
  have nx53 : nxA bst y8 SL53 = bwv (RRb + 32 * 1001) := by
    have := M.nx53
    change nxA bst y8 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1001#u64 at this
    rwa [e53, e1001] at this
  have c1000 : capA bst y8 (bwv (RRb + 32 * 1000)) = .SchedContext (bwv UTb) 7#u64 := by
    have := M.old.slSc
    change capA bst y8 (mainSlot (bwv RRb) 1000#u64) = .SchedContext (bwv UTb) 7#u64 at this
    rwa [e1000] at this
  have c53 : capA bst y8 SL53 = .Untyped (bwv UTb) 20#u64 8192#u64 false := by
    have := M.slUt
    change capA bst y8 (mainSlot (bwv RRb) 53#u64) = _ at this
    rwa [e53] at this
  have eext : tcbExt (bwv RRb) epCf = mainSlot (bwv RRb) 2#u64 := rfl
  have m2 : mainSlot (bwv RRb) 2#u64 ∈ g3.OS := by rw [sl_eq _ (by simp)]; exact mOS _ (by simp)
  have Msg : RtMsg (rcPre (usrS4 RT y8 epBl epRl) RT) RT (bwv RRb) (bwv IPb) (bwv UTb) 8192#u64 2#u64 0#u64 epCf :=
    { cptr := ep_regs hT (by simp [epRl])
      info := ep_regs hT (by simp [epRl])
      x2 := ep_regs hT (by simp [epRl])
      x3 := ep_regs hT (by simp [epRl])
      x4 := ep_regs hT (by simp [epRl])
      x5 := ep_regs hT (by simp [epRl])
      ibne := fun h => by have := congrArg UScalar.val h; rw [vIP] at this; norm_num at this
      w5 := (ep_w hT).1
      w6 := (ep_w hT).2.1
      w122 := (ep_w hT).2.2
      capUT := by rw [esrc, kA.capA m53]; exact c53
      capCN := by rw [eext, kA.capA m2]; exact M.old.slCn }
  have child : ∀ v, cdt.ensure_no_children bst (rcPre (usrS4 RT y8 epBl epRl) RT) (tcbSrc (bwv RRb) epCf) ≠
      ok (core.result.Result.Ok v) := by
    rw [esrc, ensure_no_children_osKeep kA m53 (fun _ => by rw [nx53]; exact mOS 1001 (by norm_num))]
    have hkey : RngKeyA (.SchedContext (bwv UTb) 7#u64) := by
      have h := physA_eq (.SchedContext (bwv UTb) 7#u64)
      simp only [objects.cap_is_physical] at h
      exact ⟨(okinj h).symm, rfl, rfl⟩
    have hptr : ptrA (.SchedContext (bwv UTb) 7#u64) = bwv UTb := ptrA_sc _ _
    refine child_of_exit exit8 m53 c53 (mOS 1000 (by norm_num)) (by rw [c1000]; exact hkey) ?_ ?_
    · rw [c1000, hptr]
    · rw [c1000, hptr, vUT]; norm_num
  have Tgt : RtTgt (rcPre (usrS4 RT y8 epBl epRl) RT) (bwv RRb) (bwv UTb) 8192#u64 EP 4#u64 epCf :=
    { child := child
      align := ep_align
      lo := by rw [vUT, vE]; simp
      fits := by rw [vUT, vE]; show _ ≤ UTb + 2 ^ (20#u64 : U64).val; norm_num
      dest := by
        rw [e1002, kA.capA (mOS 1002 (by norm_num))]
        have h : capA bst y8 (tcbDst (bwv RRb) epCf) = .Null := M.slFree
        rwa [e1002] at h
      win := rtWin_utb }
  have clk : ClockStill (st := bst) AR1 a (rcPre (usrS4 RT y8 epBl epRl) RT) := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT)
        (bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT)) layout.node.CUR_TIME) = wNow := oldx.curTime
    show AR1.now a = ok (bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT)
      (bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT)) layout.node.CUR_TIME), _)
    rw [e]; exact main_now a ha
  have hcons : bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.nodeA (rcPre (usrS4 RT y8 epBl epRl) RT) layout.node.CONSUMED) = 0#u64 :=
    oldx.consumed
  have hbud : BudArchOK a (rcPre (usrS4 RT y8 epBl epRl) RT) (fun mb =>
      (bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.nodeA (rcPre (usrS4 RT y8 epBl epRl) RT) layout.node.CONSUMED)).val ≤ sl.val ∧
        mb.val ≤ sl.val - (bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT)
          (bL.nodeA (rcPre (usrS4 RT y8 epBl epRl) RT) layout.node.CONSUMED)).val) := by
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
  have SC3 : CurScRun (rcPre (usrS4 RT y8 epBl epRl) RT) RT (bwv SCb) := by
    refine { sc0 := oldx.rsc0, rmax := ?_, maxne := ?_, maxal := ?_, cons := hcons }
    · show bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (maxA (bwv SCb)) ≠ 0#u64
      have e := oldx.rscMax
      change bL.mem _ (maxA (bwv SCb)) = (mainP8 sl y5).mx at e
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
  have hhd : bL.rhead (rcPre (usrS4 RT y8 epBl epRl) RT) (bwv SCb) = 0#u64 := oldx.rscHead
  have hraS : bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) (raA (bwv SCb) 0#u64) = sl := oldx.rscRh.2
  -- the geometry: the source slot's successor is the word `nx53`
  have al53 : Aligned (wa SL53 24#u64) := by
    have hsl53 : (SL53).val = RRb + 32 * 53 := bwv_val (by omega)
    unfold Aligned
    rw [waL _ _ 24 (by simp) (by rw [hsl53]; norm_num), hsl53]
  have alst : Aligned (stA RT) := by
    unfold Aligned; rw [vStA tcbRT, vRT]
  have hnxx : nxA bst (bL.wr (rcPre (usrS4 RT y8 epBl epRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) epCf) =
      bwv (RRb + 32 * 1001) := by
    have hsl53 : (SL53).val = RRb + 32 * 53 := bwv_val (by omega)
    rw [esrc, ← nx53]
    unfold nxA
    rw [bL.mem_wr_ne alst al53 (fun e => by
      rw [vStA tcbRT, vRT, waL _ _ 24 (by simp) (by rw [hsl53]; norm_num), hsl53] at e
      omega), (kA SL53 m53).2.2.2]
  have Gm : EpGeom (rcPre (usrS4 RT y8 epBl epRl) RT) g3.H RT (bwv SCb) (bwv RRb)
      (nxA bst (bL.wr (rcPre (usrS4 RT y8 epBl epRl) RT) (stA RT) sched.TS_RESTART) (tcbSrc (bwv RRb) epCf)) EP := by
    refine epGeom_main (tt := TT) (R1.placed.ksb rfl |> fun _ => ?_) ?_ tt_align (by rw [vT]; omega) (by rw [vT]; norm_num)
      (by rw [vE]; omega) (fun u hu => ?_) (Or.inr (Or.inl ?_))
    · exact wU.1.trans hkx
    · exact wU.2.1.trans hcx
    · exact M.tcbs u hu
    · rw [hnxx, bwv_val (n := RRb + 32 * 1001) (by omega), vRR]
      omega
  -- the entry and the step
  have E0 := S1aExitState.user exit8 ni hW w hP2
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  obtain ⟨g9, y9, a9, step, esys, Rg, wr, pl, hEp, hnone, htcbs, hCs, hrest⟩ :=
    ep_retype E2 R4 (by rw [vRR]; norm_num) Msg Tgt clk hhd hraS hbud KT SC3 Gm rfl rfl
  have run9 := S1aRunG.next run8 ni hW w hP2 u uv step
  have exit9 := S1aStepG.exit Wit2.ar1_total E2 step
  obtain ⟨-, -, -, -, -, -, -, -, same⟩ := hrest
  exact ⟨g9, y9, a9, run9, exit9, step, esys, Rg, pl, hEp, hnone, same⟩

end

end Fl4ProofsA64.P3.Wit
