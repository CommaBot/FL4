import Fl4ProofsA64.P3.S1aMain8
import Fl4ProofsA64.P3.S1aMainEpGeom
import Fl4ProofsA64.P3.S1aMainEpUsr
import Fl4ProofsA64.P3.S1aMainUsrApart
import Fl4ProofsA64.P3.S1aMainRun3Y2
import Fl4ProofsA64.P3.S1aMainRtWin
import Fl4ProofsA64.P3.S1aMainW3Apart
import Fl4ProofsA64.P3.S1aMainOfW

/-!
P3 (aarch64, W36, c3): **main-line step 9 assembled on `MainRun8Post`** (`main_run_9_step`): the user step, `Untyped_Retype` of an Endpoint into root slot `1002`, one step of the run, with what step 10 reads at the exit (`MainOld`, the unchanged words, the new thread's words, the Endpoint).

Premises: `MainRun8Post` (the conclusion of `main_run_8`, `S1aMainRun8`; a hypothesis of `main_run_9_step`, discharged in `S1aMainRun9Closed`), `MIN_BUDGET ≤ sl`, `WClock`. No [S]/[J]. New file only.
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

/-- **A word off the regions `MainOld` pins is no pinned word** (the root thread's five pinned words excepted by value). -/
theorem notPinOld_of {p : MainP} {y : BS} {b : U64}
    (hr : b.val ≠ p.r.val + 3440 ∧ b.val ≠ p.r.val + 3448 ∧ b.val ≠ p.r.val + 3520 ∧ b.val ≠ p.r.val + 3432 ∧ b.val ≠ p.r.val + 3368)
    (hsc : b.val < p.sc.val ∨ p.sc.val + 128 ≤ b.val) (hrsc : b.val < p.rsc.val ∨ p.rsc.val + 128 ≤ b.val)
    (hidl : b.val < p.idl.val ∨ p.idl.val + 4096 ≤ b.val) (hcn : b.val < p.cn.val ∨ p.cn.val + 2 ^ 18 ≤ b.val)
    (hnode : ∀ o : U64, o.val < 4288 → bL.nodeAt y (bL.cpu y) o ≠ b)
    (hdt : b ≠ wa (bL.ksb y) layout.ks.DOMAIN_TIME) (hcd : b ≠ wa (bL.ksb y) layout.ks.CUR_DOMAIN) :
    ¬ MainPinOld p y b := by
  have nd : ∀ o : U64, o.val < 4288 → b ≠ bL.nodeA y o := fun o ho e => hnode o ho e.symm
  rintro (⟨h1, h2, -⟩ | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
  · omega
  · omega
  · exact hr.1 h
  · exact hr.2.1 h
  · exact hr.2.2.1 h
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
  · exact hr.2.2.2.1 h
  · exact hr.2.2.2.2 h

/-- **The words entry 9 may write, as numbers** (the root thread's `STATE`, `FAULT_IP`, `DEBUG_PREV`; the idle TCB's; the new thread's window; the node words; root slots `53`, `1001`'s `PREV`, `1002`). -/
def W9Num (b : U64) : Prop := W3Num TT b ∨ (RRb + 32064 ≤ b.val ∧ b.val < RRb + 32096)

/-- **The post-condition of `main_run_9`**: `MainRun8Post`, then step 9's run, exit state, step, `syscall` equation, `RunCtx`, `SysPlace`,
the heap facts for the Endpoint, what step 10 reads, and `ksb`/`cpu` unchanged. The existentials `g9 y9 a9` are outside. -/
def MainRun9Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (H' : Heap) (OS1 : Set U64)
    (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS) (a' a1 a2 : WA) (y2 : BS) (a4 : WA)
    (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z y y8 : BS)
    (g9 : S1aG BS) (y9 : BS) (a9 : WA) : Prop :=
  MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 ∧
      S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g9 y9 ∧
      S1aExitState bst AR1 g9.H g9.Cs g9.OS g9.Vc g9.Uq g9.Pt g9.Pp g9.Tb g9.Hr g9.Te {bwv KTb} g9.U g9.Lv Re g9.bits (fun _ => 1)
        Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g9.Ty y9 ∧
      S1aStepG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
        (rcExtra (tcbExt (bwv RRb) epCf)) (tcbSrc (bwv RRb) epCf) g3 (usrS4 RT y8 epBl epRl) g9 y9 ∧
      syscall.syscall bst AR1 (usrS4 RT y8 epBl epRl) a fl4_abi.syscall.SysSend false = ok (false, y9, a9) ∧
      RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) y9 ∧
      SysPlace bst g9.H g9.Cs g9.H.frame g9.H.replies g9.H.ntfns g9.OS y9 (rcExtra (tcbExt (bwv RRb) epCf)) (tcbSrc (bwv RRb) epCf) ∧
      g9.H EP = some .ep ∧ g3.H EP = none ∧ (∀ x, x ≠ EP → g9.H x = g3.H x) ∧
      -- what step 10 reads: `Main8`'s old part at `y9`, the words entry 9 leaves alone, the new thread's words, the Endpoint
      MainOld g9.H (mainP8 sl y5) y9 ∧
      (∀ b : U64, Aligned b → ¬ W9Num b → bL.mem y9 b = bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) b) ∧
      (∀ F : U64, (224 ≤ F.val ∨ F.val % 32 = 0 ∨ F.val % 32 = 8) → F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3584 →
        bL.mem y9 (wa TT F) = bL.mem y8 (wa TT F)) ∧
      capA bst y9 (mainSlot (bwv RRb) 1002#u64) = .Endpoint EP 0#u64 true true true true ∧
      bL.mem y9 (epHeadA EP) = 0#u64 ∧ bL.mem y9 (wa EP layout.ep.TAIL_STATE) = 0#u64 ∧ Aligned EP ∧
      (∀ b, Aligned b → InObj EP .ep b → OutsideObjs bst g3.H.tcbs g3.Cs y9 b ∧ b ∉ g9.H.omega) ∧
  bL.ksb y9 = KB ∧ bL.cpu y9 = 0#u64 ∧
  capA bst y9 (mainSlot (bwv RRb) 1001#u64) = .Thread TT ∧
  -- the exit record: the heap is `g3.H` with the Endpoint added, `q9` is pinned by the decode
  (∃ (q9 : BS) (a1 ad : WA),
    syscall.budget_ok bst AR1 (rcPre (usrS4 RT y8 epBl epRl) RT) a = ok (true, rcPre (usrS4 RT y8 epBl epRl) RT, a1) ∧
    untyped.decode bst AR1 (rcPre (usrS4 RT y8 epBl epRl) RT) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc (bwv RRb) epCf)
      (.Untyped (bwv UTb) epCf.sb 8192#u64 false) (bwv IPb) (rcExtra (tcbExt (bwv RRb) epCf)) = ok (core.result.Result.Ok (), q9, ad) ∧
    g9 = { g3 with H := Function.update g3.H EP (some .ep), OS := s1aRtSlots g3.OS false 2#u64 0#u64 EP 1#u64,
                   Hr := HvRt bst (s1aRtSlots g3.OS false 2#u64 0#u64 EP 1#u64) q9, U := rtUserSet g3.U EP 2#u64 0#u64 1#u64 }) ∧
  -- the source Untyped's new free index and CDT successor (the Endpoint's slot)
  capA bst y9 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8208#u64 false ∧
  nxA bst y9 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1002#u64

/-- An Endpoint is `2^4` bytes. -/
theorem ep_retype_size : untyped.retype_size 2#u64 0#u64 = ok (core.result.Result.Ok 4#u64) := by
  unfold untyped.retype_size
  rw [if_neg (by simp [fl4_abi.consts.object.Count]), object_size_eqA 2#u64 0#u64 (by norm_num), bind_ok]
  dsimp only
  rw [if_neg (by simp)]
  simp_all [fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped, fl4_abi.consts.object.SchedContext,
    fl4_abi.consts.bits.MAX_UNTYPED, fl4_abi.consts.bits.MIN_UNTYPED, fl4_abi.consts.bits.MIN_SCHED_CONTEXT, zA]

set_option maxHeartbeats 2000000 in
/-- **Step 9 as a step of the run, from the exit of entry 8** (module docstring). -/
theorem main_run_9_step {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {H' : Heap} {OS1 : Set U64} {q : BS}
    {aligned nt us win : U64} {g' : S1aG BS} {res : Bool} {s' : BS} {a' a1 a2 : WA} {y2 : BS} {a4 : WA}
    {g3 : S1aG BS} {y3 : BS} {a5 : WA} {q3 : BS} {H3 : Heap} {a6 a7 : WA} {y4 y5 z y y8 : BS}
    (P : MainRun8Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) :
    ∃ (g9 : S1aG BS) (y9 : BS) (a9 : WA),
      MainRun9Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 g9 y9 a9 := by
  have P0 := P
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
      exact notPinOld_of ⟨by have := o.r; omega, by have := o.r; omega, by have := o.r; omega, by have := o.r; omega, by have := o.r; omega⟩ o.sc o.rsc o.idl o.cn o.node o.dt o.cd
    · have g1 : (mainP8 sl y5).r.val + 256 ≤ b.val := h1
      have g2 : b.val < (mainP8 sl y5).r.val + 552 := h2
      have scR : (mainP8 sl y5).sc.val + 128 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).sc.val := M.dSc.scR
      have rscR : (mainP8 sl y5).rsc.val + 128 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).rsc.val := M.dRsc.scR
      have cnR : (mainP8 sl y5).cn.val + 2 ^ 18 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).cn.val := M.dRsc.cnR
      have idR : (mainP8 sl y5).idl.val + 4096 ≤ (mainP8 sl y5).r.val ∨ (mainP8 sl y5).r.val + 4096 ≤ (mainP8 sl y5).idl.val := ID0.ir
      refine notPinOld_of ⟨by omega, by omega, by omega, by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)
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
  obtain ⟨capY, ehead, etail, eal, eout, -, tcbKeep, ⟨nfi', hnfi, capS⟩, same, hg9⟩ := hrest
  have djd : djA (bwv RRb) epCf.d 0 = bwv (RRb + 32 * 1002) := by
    have z : wa epCf.d (⟨BitVec.ofNat 64 0⟩ : U64) = epCf.d := by
      apply UScalar.eq_of_val_eq
      have v0 : (⟨BitVec.ofNat 64 0⟩ : U64).val = 0 := rfl
      rw [core.num.U64.wrapping_add_val_eq, v0]; simp [U64.size_def, U64.numBits]
    refine Eq.trans ?_ e1002
    unfold djA
    rw [z]
    rfl
  -- entry 9 writes `W9Num` words only (from the state with `FAULT_IP` written)
  have alF : Aligned (Endp.regA RT layout.reg.FAULT_IP) := by
    have va := Endp.regA_val hT (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP])
    have := hT.align
    unfold Aligned
    omega
  have keepW : ∀ b : U64, Aligned b → ¬ W9Num b → bL.mem y9 b = bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) b := by
    intro b al hn
    have vF : (Endp.regA RT layout.reg.FAULT_IP).val = RTb + 528 := by
      rw [Endp.regA_val hT (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP]), show (RT).val = RTb from vRT,
        show layout.reg.FAULT_IP.val = 34 by simp [layout.reg.FAULT_IP]]
    have hF : b ≠ Endp.regA RT layout.reg.FAULT_IP := fun e => hn (Or.inl (Or.inr (Or.inl (by rw [e, vF]))))
    have node : ∀ o : U64, o.val < 4288 → (o.val = 16 ∨ o.val = 80 ∨ o.val = 56 ∨ o.val = 120 ∨ o.val = 128 ∨ o.val = 88) →
        b ≠ bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT)) o := fun o ho hv e => by
      have v := nodeAt_val R1.placed ho
      have c0 : bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT) = 0#u64 := wU.2.1.trans hcx
      have k0 : bL.ksb (rcPre (usrS4 RT y8 epBl epRl) RT) = KB := wU.1.trans hkx
      have nb : bL.nodeBase (rcPre (usrS4 RT y8 epBl epRl) RT) 0#u64 = KBn + 223488 := by
        unfold LawfulStore.nodeBase
        rw [k0]
        simp
      rw [← e, c0, nb] at v
      refine hn (Or.inl ?_)
      unfold W3Num
      omega
    have vsrc : (tcbSrc (bwv RRb) epCf).val = RRb + 1696 := by rw [esrc, bwv_val (n := RRb + 32 * 53) (by omega)]
    have v1001 : (bwv (RRb + 32 * 1001)).val = RRb + 32032 := by rw [bwv_val (by omega)]
    have vd : (djA (bwv RRb) epCf.d 0).val = RRb + 32064 := by
      have b1 : (bwv (RRb + 32 * 1002)).val = RRb + 32 * 1002 := bwv_val (by omega)
      have b2 := congrArg UScalar.val djd
      omega
    refine (wr.2.2 b al ?_).trans (bL.mem_wr_ne alF al (fun h => hF (UScalar.eq_of_val_eq h).symm)).symm
    rintro (e | e | e | e)
    · exact hF e
    · exact hn (Or.inl (Or.inl (by rw [e, vStA hT, vRT])))
    · rw [hnxx] at e
      rcases e with h | h | h | ⟨-, h⟩ | ⟨i, hi, h⟩ | ⟨h, -, -⟩ | h | ⟨u, hu, h⟩
      · exact hn (Or.inl (by unfold W3Num; rw [h, vsrc]; omega))
      · exact hn (Or.inl (by unfold W3Num; rw [h, waL _ _ 8 (by simp) (by rw [vsrc]; norm_num), vsrc]; omega))
      · exact hn (Or.inl (by unfold W3Num; rw [h, waL _ _ 24 (by simp) (by rw [vsrc]; norm_num), vsrc]; omega))
      · exact hn (Or.inl (by unfold W3Num; rw [h, waL _ _ 16 (by simp) (by rw [v1001]; norm_num), v1001]; omega))
      · have i0 : i = 0 := by omega
        subst i0
        refine hn (Or.inr ?_)
        rcases h with h | h | h | h
        · rw [h, vd]; omega
        · rw [h, waL _ _ 8 (by simp) (by rw [vd]; norm_num), vd]; omega
        · rw [h, waL _ _ 16 (by simp) (by rw [vd]; norm_num), vd]; omega
        · rw [h, waL _ _ 24 (by simp) (by rw [vd]; norm_num), vd]; omega
      · exact absurd h (by unfold WKA; simp)
      · refine node layout.node.DEBUG_TCBS (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS]) ?_
        rw [h]
        exact (nodeAt_of_ksb (LawfulStore.ksb_wr ..) 0#u64 layout.node.DEBUG_TCBS).trans
          (congrArg (fun cpu => bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT) cpu layout.node.DEBUG_TCBS) (wU.2.1.trans hcx).symm)
      · have hu3 := M.tcbs u hu
        have ua : TcbAddr u := by
          rcases hu3 with e' | e' | e'
          · rw [e']; exact ID0.ti
          · rw [e']; exact hT
          · rw [e']; exact M.dRsc.tt
        have vdp : (dpA u).val = u.val + 3584 := by
          unfold dpA; rw [waV (by have := ua.fits; simp; omega)]; simp
        refine hn (Or.inl ?_)
        unfold W3Num
        rw [h, vdp]
        rcases hu3 with e' | e' | e'
        · have : u.val = IBn := by rw [e']; show (bwv (IB : U64).val).val = _; rw [bwv_val (by rw [ibv]; norm_num), ibv]
          omega
        · have : u.val = RTb := by rw [e']; exact vRT
          omega
        · have : u.val = (TT).val := by rw [e']; rfl
          omega
    · unfold SchedResW at e
      rcases e with e | e | e | e | e <;>
        exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
          layout.node.IPI_PENDING_HI]) (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
          layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e
  -- slot `1001`'s two cap words are not written by entry 9 (only its `PREV` is): `Thread TT` survives to `y9`
  have cap1001 : capA bst y9 (mainSlot (bwv RRb) 1001#u64) = .Thread TT := by
    have v1001 : (bwv (RRb + 32 * 1001)).val = RRb + 32032 := by rw [bwv_val (by omega)]
    have vsrc : (tcbSrc (bwv RRb) epCf).val = RRb + 1696 := by rw [esrc, bwv_val (n := RRb + 32 * 53) (by omega)]
    have vd : (djA (bwv RRb) epCf.d 0).val = RRb + 32064 := by
      have b1 : (bwv (RRb + 32 * 1002)).val = RRb + 32 * 1002 := bwv_val (by omega)
      have b2 := congrArg UScalar.val djd
      omega
    have vF : (Endp.regA RT layout.reg.FAULT_IP).val = RTb + 528 := by
      rw [Endp.regA_val hT (i := layout.reg.FAULT_IP) (by simp [layout.reg.FAULT_IP]), show (RT).val = RTb from vRT,
        show layout.reg.FAULT_IP.val = 34 by simp [layout.reg.FAULT_IP]]
    have keep1 : ∀ b : U64, Aligned b → (b.val = RRb + 32032 ∨ b.val = RRb + 32040) →
        bL.mem y9 b = bL.mem y8 b := fun b al hb => by
      have hF : b ≠ Endp.regA RT layout.reg.FAULT_IP := fun e => by rw [e, vF] at hb; omega
      have node : ∀ o : U64, o.val < 4288 → (o.val = 16 ∨ o.val = 80 ∨ o.val = 56 ∨ o.val = 120 ∨ o.val = 128 ∨ o.val = 88) →
          b ≠ bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT)) o := fun o ho hv e => by
        have v := nodeAt_val R1.placed ho
        have c0 : bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT) = 0#u64 := wU.2.1.trans hcx
        have k0 : bL.ksb (rcPre (usrS4 RT y8 epBl epRl) RT) = KB := wU.1.trans hkx
        have nb : bL.nodeBase (rcPre (usrS4 RT y8 epBl epRl) RT) 0#u64 = KBn + 223488 := by
          unfold LawfulStore.nodeBase
          rw [k0]
          simp
        rw [← e, c0, nb] at v
        omega
      have uk : ¬ UsrAW epBl epRl RT b := fun hu => by
        have := ap b hu (bwv (RRb + 32 * 1001)) (mOS 1001 (by norm_num))
        apply this
        rw [v1001]; omega
      refine (wr.2.2 b al ?_).trans ((bL.mem_wr_ne alF al (fun h => hF (UScalar.eq_of_val_eq h).symm)).symm.trans (wU.2.2 b al uk))
      rintro (e | e | e | e)
      · exact hF e
      · rw [e, vStA hT, vRT] at hb; omega
      · rw [hnxx] at e
        rcases e with h | h | h | ⟨-, h⟩ | ⟨i, hi, h⟩ | ⟨h, -, -⟩ | h | ⟨u, hu, h⟩
        · rw [h, vsrc] at hb; omega
        · rw [h, waL _ _ 8 (by simp) (by rw [vsrc]; norm_num), vsrc] at hb; omega
        · rw [h, waL _ _ 24 (by simp) (by rw [vsrc]; norm_num), vsrc] at hb; omega
        · rw [h, waL _ _ 16 (by simp) (by rw [v1001]; norm_num), v1001] at hb; omega
        · have i0 : i = 0 := by omega
          subst i0
          rcases h with h | h | h | h
          · rw [h, vd] at hb; omega
          · rw [h, waL _ _ 8 (by simp) (by rw [vd]; norm_num), vd] at hb; omega
          · rw [h, waL _ _ 16 (by simp) (by rw [vd]; norm_num), vd] at hb; omega
          · rw [h, waL _ _ 24 (by simp) (by rw [vd]; norm_num), vd] at hb; omega
        · exact absurd h (by unfold WKA; simp)
        · refine node layout.node.DEBUG_TCBS (by simp [layout.node.DEBUG_TCBS]) (by simp [layout.node.DEBUG_TCBS]) ?_
          rw [h]
          exact (nodeAt_of_ksb (LawfulStore.ksb_wr ..) 0#u64 layout.node.DEBUG_TCBS).trans
            (congrArg (fun cpu => bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT) cpu layout.node.DEBUG_TCBS) (wU.2.1.trans hcx).symm)
        · have hu3 := M.tcbs u hu
          have ua : TcbAddr u := by
            rcases hu3 with e' | e' | e'
            · rw [e']; exact ID0.ti
            · rw [e']; exact hT
            · rw [e']; exact M.dRsc.tt
          have vdp : (dpA u).val = u.val + 3584 := by
            unfold dpA; rw [waV (by have := ua.fits; simp; omega)]; simp
          rw [h, vdp] at hb
          rcases hu3 with e' | e' | e'
          · have : u.val = IBn := by rw [e']; show (bwv (IB : U64).val).val = _; rw [bwv_val (by rw [ibv]; norm_num), ibv]
            omega
          · have : u.val = RTb := by rw [e']; exact vRT
            omega
          · have : u.val = (TT).val := by rw [e']; rfl
            omega
      · unfold SchedResW at e
        rcases e with e | e | e | e | e <;>
          exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM, layout.node.IPI_PENDING,
            layout.node.IPI_PENDING_HI]) (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
            layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e
    have sv : (mainSlot (bwv RRb) 1001#u64).val = RRb + 32032 := by rw [sl_eq 1001#u64 (by simp)]; exact v1001
    have al0 : Aligned (mainSlot (bwv RRb) 1001#u64) := by unfold Aligned; omega
    have al8 : Aligned (wa (mainSlot (bwv RRb) 1001#u64) 8#u64) := by
      unfold Aligned; rw [waL _ _ 8 (by simp) (by rw [sv]; norm_num), sv]
    have k0 := keep1 _ al0 (Or.inl sv)
    have k8 := keep1 _ al8 (Or.inr (by rw [waL _ _ 8 (by simp) (by rw [sv]; norm_num), sv]))
    unfold capA
    rw [k0, k8]
    exact M.slNew
  -- `MainOld` at `y9`: `W9Num` words are not pinned and not changing
  have G : W3Geo (mainP8 sl y5) mainCf (rcPre (usrS4 RT y8 epBl epRl) RT) (rcPre (usrS4 RT y8 epBl epRl) RT) :=
    { hk := rfl, hd := rfl, hr := rfl, hcn := rfl, hrsc := rfl, hsc := rfl,
      hidl := by show (bwv (IB : U64).val).val = _; rw [bwv_val (by rw [ibv]; norm_num), ibv]
      hksb := wU.1.trans hkx, hcpu := wU.2.1.trans hcx, hks := rfl, hcs := rfl, ht4 := tt_align,
      htlo := by show _ ≤ (TT).val; omega
      hthi := by show (TT).val + 4096 ≤ _; rw [vT]; norm_num }
  have apart : ∀ b : U64, W9Num b → ¬ MainPinOld (mainP8 sl y5) (rcPre (usrS4 RT y8 epBl epRl) RT) b ∧
      ¬ MainChgOldAddr (mainP8 sl y5) (rcPre (usrS4 RT y8 epBl epRl) RT) b := by
    rintro b (h | ⟨h1, h2⟩)
    · exact G.apart_of_num h
    · refine ⟨fun hp => ?_, fun hc => ?_⟩
      · have := G.pin_num hp
        clear hp
        omega
      · have := G.chg_num hc
        omega
  have kc : ∀ b : U64, Aligned b → MainChgOldAddr (mainP8 sl y5) (rcPre (usrS4 RT y8 epBl epRl) RT) b →
      bL.mem y9 b = bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) b := fun b al hc =>
    keepW b al (fun h => (apart b h).2 hc)
  have wr' : WritesIn bst (rcPre (usrS4 RT y8 epBl epRl) RT) y9 (fun b => Aligned b ∧ W9Num b) := by
    refine ⟨wr.1.trans (LawfulStore.ksb_wr ..).symm, wr.2.1.trans (LawfulStore.cpu_wr ..).symm, fun b al hb => ?_⟩
    exact keepW b al (fun h => hb ⟨al, h⟩)
  have hcn : bL.cpu y9 = bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT) := wr'.2.1
  have hksn : bL.ksb y9 = bL.ksb (rcPre (usrS4 RT y8 epBl epRl) RT) := wr'.1
  have cnA := M.old.cnAl
  have scs : ∀ x ∈ g3.H.scs, x ∈ g9.H.scs := fun x hx => by
    have ne : x ≠ EP := fun e => by
      obtain ⟨z, hz⟩ := hx
      rw [e, hnone] at hz
      cases hz
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (same x ne).trans hz⟩
  have old9 : MainOld g9.H (mainP8 sl y5) y9 := by
    refine MainOld.of_writes (p := mainP8 sl y5) (v := (mainP8 sl y5).vals) (T := g3.H.tcbs) oldx wr' (fun b _ h => (apart b h.2).1) R1.placed
      (mainFit_boot TT sl |> fun f => { tr := f.tr, ti := f.ti, scFit := f.scFit, rscFit := f.rscFit, cnFit := f.cnFit }) scs ?_
    have alC : ∀ b : U64, MainChgOldAddr (mainP8 sl y5) (rcPre (usrS4 RT y8 epBl epRl) RT) b → b.val % 8 = 0 →
        bL.mem y9 b = bL.mem (rcPre (usrS4 RT y8 epBl epRl) RT) b := fun b h h8 => kc b h8 h
    have e2 : (wa (mainSlot (bwv RRb) 2#u64) 24#u64).val = RRb + 88 := by
      have e : (mainSlot (bwv RRb) 2#u64).val = RRb + 64 := by
        rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR]; rfl
      rw [waL _ _ 24 (by simp) (by rw [e]; norm_num), e]
    have e3 : (wa (mainSlot (bwv RRb) 3#u64) 24#u64).val = RRb + 120 := by
      have e : (mainSlot (bwv RRb) 3#u64).val = RRb + 96 := by
        rw [mainSlot_val (by rw [vRR]; norm_num) (by norm_num), vRR]; rfl
      rw [waL _ _ 24 (by simp) (by rw [e]; norm_num), e]
    have esc : (scTcbA (mainP8 sl y5).sc).val % 8 = 0 := by
      have al := oldx.scAl
      have f := (mainFit_boot TT sl).scFit
      change (mainP8 sl y5).sc.val % 8 = 0 at al
      change (mainP8 sl y5).sc.val + 128 ≤ 2 ^ 64 at f
      unfold scTcbA
      rw [waV (by simp [layout.sc.TCB]; omega)]
      simp [layout.sc.TCB]; omega
    refine { nxCn := ?_, nxVs := ?_, scTcb := ?_, q255 := ?_ }
    · exact (alC _ (Or.inl rfl) (by show (wa (mainSlot (bwv RRb) 2#u64) 24#u64).val % 8 = 0; rw [e2])).trans oldx.nxCn
    · exact (alC _ (Or.inr (Or.inl rfl)) (by show (wa (mainSlot (bwv RRb) 3#u64) 24#u64).val % 8 = 0; rw [e3])).trans oldx.nxVs
    · exact (alC _ (Or.inr (Or.inr (Or.inl rfl))) esc).trans oldx.scTcb
    · have lt : (rqOff 255#u64).val < 4288 := by
        have h255 : (255#u64).val = 255 := by simp
        rw [rqOff_val (p := 255#u64) (by omega)]; omega
      have h8 : (rqOff 255#u64).val % 8 = 0 := by
        have h255 : (255#u64).val = 255 := by simp
        rw [rqOff_val (p := 255#u64) (by omega)]; omega
      have h := alC _ (Or.inr (Or.inr (Or.inr rfl))) (nodeAt_aligned R1.placed lt h8)
      have q := oldx.q255
      unfold LawfulStore.rqQ at q ⊢
      rw [hcn, nodeAt_of_ksb hksn, h]
      exact q
  have ttKeep : ∀ F : U64, (224 ≤ F.val ∨ F.val % 32 = 0 ∨ F.val % 32 = 8) → F.val < 4096 → F.val % 8 = 0 → F.val ≠ 3584 →
      bL.mem y9 (wa TT F) = bL.mem y8 (wa TT F) := fun F h1 h2 h3 h4 => by
    have tt : TcbAddr TT := M.dRsc.tt
    have v : (wa TT F).val = UTb + 4096 + F.val := by
      rw [waV (by have := tt.fits; omega), vT]
    refine (tcbKeep TT F M.tIn (fun e => by have := congrArg UScalar.val e; rw [vT, vRT] at this; omega) h1 h2 h3 h4).trans
      (wU.2.2 _ (by unfold Aligned; omega) ?_)
    intro hu
    rcases hu with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ | e
    · have := ep_bl_page q hq
      rw [e, v] at this
      omega
    · have h37 := ep_rl_lt q hq
      have h5 : (wa TT F).val = (RT).val + 256 + 8 * q.1.val := by rw [e]; exact Endp.regA_val hT (i := q.1) h37
      have vr : (RT).val = RTb := vRT
      omega
    · have e34 : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
      have h5 : (wa TT F).val = (RT).val + 256 + 8 * layout.reg.FAULT_IP.val := by
        rw [e]; exact Endp.regA_val hT (i := layout.reg.FAULT_IP) (by omega)
      have vr : (RT).val = RTb := vRT
      omega
  have cap2 : capA bst y9 (mainSlot (bwv RRb) 1002#u64) = .Endpoint EP 0#u64 true true true true := by
    rw [sl_eq 1002#u64 (by simp)]
    rw [djd] at capY
    exact capY
  have hg9' : ∃ (q9 : BS) (a1 ad : WA),
      syscall.budget_ok bst AR1 (rcPre (usrS4 RT y8 epBl epRl) RT) a = ok (true, rcPre (usrS4 RT y8 epBl epRl) RT, a1) ∧
      untyped.decode bst AR1 (rcPre (usrS4 RT y8 epBl epRl) RT) a1 fl4_abi.label.UntypedRetype 6#u64 (tcbSrc (bwv RRb) epCf)
        (.Untyped (bwv UTb) epCf.sb 8192#u64 false) (bwv IPb) (rcExtra (tcbExt (bwv RRb) epCf)) = ok (core.result.Result.Ok (), q9, ad) ∧
      g9 = { g3 with H := Function.update g3.H EP (some .ep), OS := s1aRtSlots g3.OS false 2#u64 0#u64 EP 1#u64,
                     Hr := HvRt bst (s1aRtSlots g3.OS false 2#u64 0#u64 EP 1#u64) q9, U := rtUserSet g3.U EP 2#u64 0#u64 1#u64 } := by
    obtain ⟨H9, q9, a1, ad, e9, hb, hd⟩ := hg9
    have eH : H9 = Function.update g3.H EP (some .ep) := by
      have h : g9.H = H9 := by rw [e9]
      rw [← h]
      funext x
      by_cases hx : x = EP
      · rw [Function.update_apply, if_pos hx, hx]; exact hEp
      · rw [Function.update_apply, if_neg hx]; exact same x hx
    exact ⟨q9, a1, ad, hb, hd, eH ▸ e9⟩
  have src53 : capA bst y9 (mainSlot (bwv RRb) 53#u64) = .Untyped (bwv UTb) 20#u64 8208#u64 false := by
    have e : nfi' = 8208#u64 := by
      apply UScalar.eq_of_val_eq
      rw [hnfi, vE, bwv_val (n := UTb) (by norm_num), show (8208#u64 : U64).val = 8208 by simp]
    exact e ▸ capS
  have nx9 : nxA bst y9 (mainSlot (bwv RRb) 53#u64) = mainSlot (bwv RRb) 1002#u64 := by
    -- the same entry through `rt_step`, which names the decode's end `q` and the tail `q → y9`
    have hwk : ¬ WKA 2#u64 := by unfold WKA; simp
    have hcn : (bwv RRb).val + 32 * 8192 ≤ 2 ^ 64 := by rw [vRR]; norm_num
    have nv : (2#u64 : U64) ≠ fl4_abi.consts.object.ArmVcpu := by simp [fl4_abi.consts.object.ArmVcpu]
    have ns : (2#u64 : U64) ≠ fl4_abi.consts.object.ArmStage2VSpace := by simp [fl4_abi.consts.object.ArmStage2VSpace]
    obtain ⟨y', q', a'', H'', Ac1, Ub1, Ac', lo, hi', -, esys', -, -, -, E9, tail, -, a1', ad', -, hdec⟩ :=
      rt_step E2 R4 hcn Msg Tgt nv ns ep_retype_size (by simp) hwk clk hhd hraS hbud KT SC3 Gm.toRtGeom rfl rfl
        (fun _ => RtEN.fam (Or.inl (by simp)))
    have ey : y' = y9 := (Prod.mk.inj (Prod.mk.inj (ok_inj_ff (esys'.symm.trans esys))).2).1
    obtain ⟨s2, q'', a3, hst, hrt, hdec', hargs⟩ :=
      untyped.decode.rtOk Wit2.ar1_total a1' R4 hcn (by rw [vRR]; norm_num) Msg Tgt nv ns ep_retype_size (by simp)
    have eq' : q'' = q' := by
      have h := ok_inj_ff (hdec'.symm.trans hdec)
      simp only [Prod.mk.injEq] at h
      exact h.2.1
    have R1' : RunCtx bst g3.H.tcbs RT (bwv SCb) (bwv RRb) (bwv IPb) (rcPre (usrS4 RT y8 epBl epRl) RT) := R4.wrFip _
    have hnx := untyped.retype.nxSrc Wit2.ar1_total E9.rt.pre E9.rt.place E9.rt.sys E9.rt.source
      (by rw [R1'.cur]; exact hst) hargs hrt (by simp)
    rw [eq', djd] at hnx
    have es : tcbSrc (bwv RRb) epCf = mainSlot (bwv RRb) 53#u64 := rfl
    rw [es] at hnx
    have vw : (wa (mainSlot (bwv RRb) 53#u64) 24#u64).val = RRb + 32 * 53 + 24 := by
      have v : (mainSlot (bwv RRb) 53#u64).val = RRb + 32 * 53 := by
        rw [sl_eq 53#u64 (by simp), bwv_val (by simp)] <;> simp
      rw [waL _ _ 24 (by simp) (by rw [v]; norm_num), v]
    have al : Aligned (wa (mainSlot (bwv RRb) 53#u64) 24#u64) := by unfold Aligned; rw [vw]
    have k := tail.2.2 _ al (by
      rintro (e | e)
      · have h := congrArg UScalar.val e
        rw [vw, vStA hT, vRT] at h
        omega
      · have node : ∀ o : U64, o.val < 4288 → wa (mainSlot (bwv RRb) 53#u64) 24#u64 ≠
            bL.nodeAt (rcPre (usrS4 RT y8 epBl epRl) RT) (bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT)) o := fun o ho h => by
          have v := nodeAt_val R1'.placed ho
          have c0 : bL.cpu (rcPre (usrS4 RT y8 epBl epRl) RT) = 0#u64 := wU.2.1.trans hcx
          have nb : bL.nodeBase (rcPre (usrS4 RT y8 epBl epRl) RT) 0#u64 = KBn + 223488 := by
            unfold LawfulStore.nodeBase
            rw [show bL.ksb (rcPre (usrS4 RT y8 epBl epRl) RT) = KB from wU.1.trans hkx]
            simp
          rw [← h, c0, nb, vw] at v
          omega
        unfold SchedResW at e
        rcases e with e | e | e | e | e <;>
          exact node _ (by simp [layout.node.SCHED_ACTION, layout.node.ARMED, layout.node.REPROGRAM,
            layout.node.IPI_PENDING, layout.node.IPI_PENDING_HI]) e)
    rw [ey] at k
    unfold nxA at hnx ⊢
    rw [k]; exact hnx
  exact ⟨g9, y9, a9, P0, run9, exit9, step, esys, Rg, pl, hEp, hnone, same, old9, keepW, ttKeep, cap2, ehead, etail, eal, eout, hksn.trans (wU.1.trans hkx), hcn.trans (wU.2.1.trans hcx), cap1001, hg9', src53, nx9⟩

end

end Fl4ProofsA64.P3.Wit
