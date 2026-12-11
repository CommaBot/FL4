import Fl4ProofsA64.P3.S1aMainRun11Closed
import Fl4ProofsA64.P3.S1aSendOsApart
import Fl4ProofsA64.P3.S1aMainUsrApart
import Fl4ProofsA64.P3.S1aMainRunBase

/-!
P3 (aarch64, W36 slot 5): **`main_run_11_exit`**: `main_run_11` with the frame facts at the exit of entry 11 (`ExitCore`'s components): the five `HeapShape g9` fields, `ksb`, `cpu`,
`RunCtx0`, `ClockStill` and `SysPlace` at `z`. Premises as `main_run_11`; no `Post` changed. `SysPlace` and `ClockStill` are proved here (write-set leaf `S1aSendOsApart`). No [S]/[J].
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P3.Endp

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1 OpaqueWA)

local notation "wa" => core.num.U64.wrapping_add
local notation "EP" => (bwv (UTb + 8192))
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

theorem rl11_lt (wi m0 m1 m2 m3 : U64) : ∀ q ∈ rl11 wi m0 m1 m2 m3, q.1.val < 37 := by
  intro q hq
  simp only [rl11, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4, layout.reg.X5]

set_option maxHeartbeats 4000000 in
/-- **The frame facts at the exit of entry 11** (module docstring). -/
theorem main_run_11_exit {r mt sl : U64} {uw : U64 → U64} (O : OpaqueWA) (OU : OpaqueUtWA) (U : UtUw uw)
    (hsl : Fl4SpecA64.MIN_BUDGET ≤ sl.bv) (hr : specPtr r = Fl4SpecA64.armGlobalPtPtr)
    (Re bits : U64 → Nat) (a : WA)
    (ha : Wit2.WClock a (witSAc (WitMsg.retypeN 5#u64 7#u64) wNow mt sl uw).machineState) (m0 m1 m2 m3 : U64) :
    ∃ (Pp : Set U64) (H' : Heap) (OS1 : Set U64) (q : BS) (aligned nt us win : U64) (g' : S1aG BS) (res : Bool) (s' : BS)
      (a' a1 a2 : WA) (y2 : BS) (a4 : WA) (g3 : S1aG BS) (y3 : BS) (a5 : WA) (q3 : BS) (H3 : Heap) (a6 a7 : WA) (y4 y5 z y y8 : BS)
      (g9 : S1aG BS) (y9 : BS) (a9 : WA) (y10 z11 : BS),
      MainRun9Post r mt sl uw Re bits a Pp H' OS1 q aligned nt us win g' res s' a' a1 a2 y2 a4 g3 y3 a5 q3 H3 a6 a7 y4 y5 z y y8 g9 y9 a9 ∧
      MainRun10Post r mt sl uw Re bits a Pp g9 (mainP10 sl y5) EP y9 y10 ∧
      MainRun11Post r mt sl uw Re bits a Pp g9 (mainP10 sl y5) EP 4#u64 m0 m1 m2 m3 4#u64 4#u64 y10 z11 ∧
      -- `HeapShape g9`
      (TcbPlaced g9.H.tcbs ∧ (∀ x ∈ w1OS KB IB 1, x ∈ g9.OS) ∧
        (∀ x ∈ g9.OS, x ∈ w1OS KB IB 1 ∨ ((TT).val ≤ x.val ∧ x.val + 32 ≤ (TT).val + 4096)) ∧ g9.Uq = w1Ub ∧
        g9.H (bwv IPb) = some (.other 12)) ∧
      bL.ksb z11 = KB ∧ bL.cpu z11 = 0#u64 ∧ RunCtx0 bst g9.H.tcbs TT (bwv UTb) (bwv RRb) z11 ∧
      ClockStill (st := bst) AR1 a z11 ∧
      SysPlace bst g9.H g9.Cs g9.H.frame g9.H.replies g9.H.ntfns g9.OS z11 (rcExtra (tcbExt (bwv RRb) mainCf)) (bwv (RRb + 32 * 53)) := by
  obtain ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8, g9, y9, a9, y10, z11,
    P9, P10, P11⟩ := main_run_11 (r := r) (mt := mt) (sl := sl) (uw := uw) O OU U hsl hr Re bits a ha m0 m1 m2 m3
  refine ⟨Pp, H', OS1, q, aligned, nt, us, win, g', res, s', a', a1, a2, y2, a4, g3, y3, a5, q3, H3, a6, a7, y4, y5, z, y, y8,
    g9, y9, a9, y10, z11, P9, P10, P11, ?_⟩
  -- the heap shape: from step 3's record and the endpoint creation
  obtain ⟨P8, -, -, -, -, -, -, hEp, hnone, same, -, -, -, -, -, -, -, -, -, -, -, ⟨q9, a1', ad, -, -, hg9⟩, -, -⟩ := P9
  obtain ⟨P7, -, -, -, -, -, -, -, -⟩ := P8
  obtain ⟨Pold, S3, -⟩ := P7.1.1.1.1
  have hg : g3 = tcbG g' H3 q3 TT := S3.2.2.2
  have heap3 := S3.1.2.2.2.2.heap
  obtain ⟨hOS, hUq, hIP⟩ := usrFacts_y2 Pold
  have hOS3 : ∀ z ∈ g3.OS, z ∈ w1OS KB IB 1 ∨ ((TT).val ≤ z.val ∧ z.val + 32 ≤ (TT).val + 4096) := fun z hz => by
    rw [hg] at hz
    exact (s1aRtSlots_tcb z hz).imp_left (fun h => hOS ▸ h)
  have hne : bwv IPb ≠ EP := fun h => by
    have := congrArg UScalar.val h
    rw [vIP, bwv_val (n := UTb + 8192) (by norm_num)] at this
    norm_num at this
  have hE : (bwv (UTb + 8192) : U64).val = UTb + 8192 := bwv_val (by norm_num)
  have m := P10.2.2.2.2.2
  obtain ⟨Qy, Ry, qy, -⟩ := P10.2.2.2.2.1
  have hTP : TcbPlaced g9.H.tcbs := qy.tcbs
  have shape : TcbPlaced g9.H.tcbs ∧ (∀ x ∈ w1OS KB IB 1, x ∈ g9.OS) ∧
      (∀ x ∈ g9.OS, x ∈ w1OS KB IB 1 ∨ ((TT).val ≤ x.val ∧ x.val + 32 ≤ (TT).val + 4096)) ∧ g9.Uq = w1Ub ∧
      g9.H (bwv IPb) = some (.other 12) := by
    refine ⟨hTP, fun x hx => ?_, fun x hx => ?_, by rw [hg9, hg]; exact hUq, ?_⟩
    · rw [hg9]
      exact Set.mem_union_left _ (by rw [hg]; exact Set.mem_union_left _ (by rw [hOS]; exact hx))
    · rw [hg9] at hx
      rcases hx with hx | hx
      · exact hOS3 x hx
      · exact (NewSl.en_false (Or.inl rfl) hx).elim
    · rw [same _ hne]
      exact ipbPage_step3 heap3.2.2 hIP (by rw [vTT]; norm_num)
  have R : RunCtx0 bst g9.H.tcbs TT (bwv UTb) (bwv RRb) y10 := m.run
  have htIn : TT ∈ g9.H.tcbs := R.inT
  have hta : TcbAddr TT := R.taddr
  have hrIn : RT ∈ g9.H.tcbs := m.rIn
  have hra : TcbAddr RT := hTP _ hrIn
  set rl := rl11 4#u64 m0 m1 m2 m3 with hrldef
  have hrl := rl11_lt 4#u64 m0 m1 m2 m3
  obtain ⟨-, -, -, rc, -, -, -, -, -, -, -, -, wz⟩ := P11
  have wx := usr_writes (c := TT) hta (bl := []) (rl := rl) (by simp) hrl y10
  have wz : WritesIn bst (rcPre (usrS4 TT y10 [] rl) TT) z11 (SendStepW (rcPre (usrS4 TT y10 [] rl) TT) EP RT TT) := wz
  generalize rcPre (usrS4 TT y10 [] rl) TT = x at wx wz
  have kb : bL.ksb y10 = KB := m.ksb
  have c0 : bL.cpu y10 = 0#u64 := m.cpu0
  have kx := wx.1
  have cx := wx.2.1
  obtain ⟨⟨Ac, Ub, D⟩, -⟩ := P10.2.1
  have hok := D.ch.del.heap
  have hsp := D.ch.col.«case».slot
  have hks : HeapKsOff g9.H (bL.ksb y10) := D.ch.hks
  have hkw := D.ch.sys.ly.ksw
  have hN : NodePlaced bst g9.H.tcbs y10 (bL.cpu y10) := R.placed
  have hNx : NodePlaced bst g9.H.tcbs x (bL.cpu x) := by rw [cx]; exact hN.ksb kx
  have ndx : ∀ o, bL.nodeAt x (bL.cpu x) o = bL.nodeAt y10 (bL.cpu y10) o := fun o => by rw [cx, nodeAt_of_ksb kx]
  have G := send_geom_of (H := g9.H) kb c0 m.dRsc m.dSc m.ksDT m.ksCD m.tcbs
  have hEn : ∀ o : U64, o.val < 4288 → bL.nodeAt x (bL.cpu x) o ≠ epHeadA EP ∧ bL.nodeAt x (bL.cpu x) o ≠ epTSA EP :=
    fun o ho => by rw [ndx]; exact G.2.1 o ho
  -- `SysPlace`
  have wOS : ∀ b, (UsrAW [] rl TT b ∨ SendStepW x EP RT TT b) → ∀ z ∈ g9.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := by
    rintro b (hu | hs)
    · have f : ∀ i : U64, i.val < 37 → b = Endp.regA TT i → ∀ z ∈ g9.OS, ¬ (z.val ≤ b.val ∧ b.val < z.val + 32) := fun i hi e' => by
        obtain ⟨K, h1, h2, ek⟩ := regA_K hta hi
        rw [e', ek]; exact os_apart_tcbw hok hsp htIn hta (by omega) h2
      rcases hu with ⟨q, hq, -⟩ | ⟨q, hq, e'⟩ | e'
      · exact absurd hq List.not_mem_nil
      · exact f _ (hrl q hq) e'
      · exact f _ (by simp [layout.reg.FAULT_IP]) e'
    · exact sendStep_os hok hsp hks hkw kx (by rw [cx, c0]; simp) hrIn hra htIn hta m.ep hEp b hs
  have hSP := sysPlace_noOS P10.2.2.2.1 (wx.trans wz) wOS
  -- `ClockStill`
  have clk10 : ClockStill (st := bst) AR1 a y10 := by
    unfold ClockStill
    refine ⟨{ a with ms := Sched.rawStateA a.ms }, ?_⟩
    have e : bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME) = wNow := m.old.curTime
    show AR1.now a = ok (bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME), _)
    rw [e]; exact main_now a ha
  have ct : bL.curTime z11 = bL.curTime y10 := by
    show bL.mem z11 (bL.nodeAt z11 (bL.cpu z11) layout.node.CUR_TIME) = bL.mem y10 (bL.nodeAt y10 (bL.cpu y10) layout.node.CUR_TIME)
    have al := nodeAt_aligned hN (off := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
    have e1 : bL.nodeAt z11 (bL.cpu z11) layout.node.CUR_TIME = bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME := by
      rw [wz.2.1, nodeAt_of_ksb wz.1]
    have a1 := wz.mem_eq (b := bL.nodeAt x (bL.cpu x) layout.node.CUR_TIME) (by rw [ndx]; exact al)
      (node_not_send hNx hTP hrIn htIn (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])
        (by simp [layout.node.CUR_TIME, layout.node.SCHED_ACTION]) hEn)
    have a2 := wx.mem_eq al (node_not_usr hN (o := layout.node.CUR_TIME) (by simp [layout.node.CUR_TIME]) htIn hta hrl)
    rw [e1, a1, ndx, a2]
  exact ⟨shape, wz.1.trans (kx.trans kb), wz.2.1.trans (cx.trans c0), rc, ClockStill.of_curTime clk10 ct, hSP⟩

end

end Fl4ProofsA64.P3.Wit
