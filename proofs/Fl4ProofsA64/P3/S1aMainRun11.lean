import Fl4ProofsA64.P3.S1aMain10
import Fl4ProofsA64.P3.S1aSendWakeStep
import Fl4ProofsA64.P3.S1aSendGeom
import Fl4ProofsA64.P3.S1aRunUser2
import Fl4ProofsA64.P3.S1aRunRead

/-!
P3 (aarch64, W36 slot 5): **entry 11 of the main line** (`main_run_11_of`): after step 10 the second thread `t` sets its `CAP`, message-tag and message
registers and calls `Send` on the endpoint at root slot 1002; the root thread, waiting there, receives the message. Hypothesis: `MainRun10Post`.
`t` stays current; the root thread is `Running` and is the only thread of the `(cpu, 255)` ready queue; the endpoint is idle.

Premises: **[P]** `hclk : ClockStill` (a closed run discharges it by the witness arch); the user's message (`n ≤ 4` registers, tag `wi`); the main-line
literals of the parameters. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Wit
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3
  Fl4ProofsA64.P0.Consts Fl4ProofsA64.P3.Endp Fl4SpecA64

noncomputable section

open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add
local notation "RT" => (bwv RTb)
local notation "TT" => (bwv (UTb + 4096))

/-- The registers `t` sets before its `Send`: the cap (root slot 1002), the message tag `wi` and the four message registers. -/
def rl11 (wi m0 m1 m2 m3 : U64) : List (U64 × U64) :=
  [(layout.reg.CAP, 1002#u64), (layout.reg.MSG_INFO, wi), (layout.reg.X2, m0), (layout.reg.X3, m1), (layout.reg.X4, m2), (layout.reg.X5, m3)]

/-- **The main-line literals of the parameters** `Main10` is stated over. -/
structure Lit11 (p : MainP) : Prop where
  r : p.r = RT
  t : p.t = TT
  rsc : p.rsc = bwv SCb
  sc : p.sc = bwv UTb
  idl : p.idl = bwv (IB : U64).val
  cn : p.cn = bwv RRb
  cp : p.cp = bwv RRb
  a0 : p.a0 = 20000#u64

/-- **The post-condition of step 11**: `y` the exit of step 10, `z` the exit of step 11. -/
def MainRun11Post (r mt sl : U64) (uw : U64 → U64) (Re bits : U64 → Nat) (a : WA) (Pp : Set U64) (g : S1aG BS) (p : MainP) (e : U64)
    (wi m0 m1 m2 m3 n w : U64) (y z : BS) : Prop :=
  let x := rcPre (usrS4 p.t y [] (rl11 wi m0 m1 m2 m3)) p.t
  S1aRunG bst AR1 {bwv KTb} Re (fun _ => 1) Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q
    (utG r mt sl uw Re bits Pp) (witSuN 5#u64 7#u64 r wNow mt sl uw) g z ∧
  S1aExitState bst AR1 g.H g.Cs g.OS g.Vc g.Uq g.Pt g.Pp g.Tb g.Hr g.Te {bwv KTb} g.U g.Lv Re g.bits (fun _ => 1)
    Wit2.ar1_plat.ipa (IB : U64).val ((IB : U64).val + 1 * 8192) S2Q g.Ty z ∧
  (∃ (b : Bool) (a' : WA), syscall.syscall bst AR1 (usrS4 p.t y [] (rl11 wi m0 m1 m2 m3)) a fl4_abi.syscall.SysSend false =
    ok (b, z, a')) ∧
  -- `t` stays current
  RunCtx0 bst g.H.tcbs p.t p.sc p.cp z ∧
  -- the root thread is `Running`, queued, alone at priority 255, with the message
  bL.mem z (stA p.r) = sched.TS_RUNNING ∧ bL.mem z (inqA p.r) = sched.Q_QUEUED ∧
  (∃ (Q : U64 → U64 → List U64) (R : U64 → List U64),
    SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H z Q R ∧ Q (bL.cpu z) 255#u64 = [p.r]) ∧
  (∀ reg ∈ msg_registers.take n.val, bL.mem z (Endp.regA p.r (regIdxA reg)) = bL.mem x (Endp.regA p.t (regIdxA reg))) ∧
  bL.mem z (Endp.regA p.r layout.reg.MSG_INFO) = w ∧ bL.mem z (Endp.regA p.r layout.reg.BADGE) = 0#u64 ∧
  -- the endpoint is idle
  bL.mem z (epHeadA e) = 0#u64 ∧ bL.mem z (epTSA e) = 0#u64 ∧
  WritesIn bst x z (SendStepW x e p.r p.t)

set_option maxHeartbeats 4000000 in
/-- **Entry 11 of the main line** (module docstring). -/
theorem main_run_11_of {r mt sl : U64} {uw : U64 → U64} {Re bits : U64 → Nat} {a : WA} {Pp : Set U64} {g : S1aG BS} {p : MainP} {e : U64}
    {y9 y : BS} {wi m0 m1 m2 m3 lb n w : U64} (L : Lit11 p) (P : MainRun10Post r mt sl uw Re bits a Pp g p e y9 y)
    (hclk : ClockStill (st := bst) AR1 a y) (hmin : ∀ mb : U64, mb.bv = MIN_BUDGET → mb.val ≤ p.a0.val)
    (hfw : msginfo.MessageInfo.from_word_clamped wi = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n })
    (hn : n.val ≤ 4)
    (hw : msginfo.MessageInfo.to_word { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } = ok w) :
    ∃ z : BS, MainRun11Post r mt sl uw Re bits a Pp g p e wi m0 m1 m2 m3 n w y z := by
  obtain ⟨prev, exit, -, hSP, ⟨Qy, Ry, qy, q0y⟩, m⟩ := P
  have R := m.run
  have M := m.dRsc
  have htT : p.t ∈ g.H.tcbs := R.inT
  have hrT : p.r ∈ g.H.tcbs := m.rIn
  have hta := R.taddr
  have hra := M.tr
  have hne : p.t ≠ p.r := fun h => M.trne (by rw [h])
  set rl := rl11 wi m0 m1 m2 m3 with hrldef
  have hrl : ∀ q ∈ rl, q.1.val < 37 := by
    intro q hq
    simp only [hrldef, rl11, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4,
        layout.reg.X5]
  have hnd : (rl.map Prod.fst).Nodup := by
    simp [hrldef, rl11, layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3,
      layout.reg.X4, layout.reg.X5]
  have h34 : ∀ q ∈ rl, q.1.val ≠ 34 := by
    intro q hq
    simp only [hrldef, rl11, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [layout.reg.CAP, layout.reg.MSG_INFO, layout.reg.X0, layout.reg.X1, layout.reg.X2, layout.reg.X3, layout.reg.X4,
        layout.reg.X5]
  -- the user step: registers of `t` only
  have ni : bL.idleW y ≠ bL.curW y := by rw [R.cur]; exact R.nidle
  have hWe : ∀ b ∈ (∅ : Set U64), b ∈ g.Uq ∧ FrBw g.H g.OS b ∧ FrCw bst g.OS y b := fun b hb => hb.elim
  have we : WritesIn bst y y (fun b => b ∈ (∅ : Set U64)) := WritesIn.refl _ _
  set s := usrS4 p.t y [] rl with hs
  have u : UserRegs bst g.H.tcbs y s := usrReg_userRegs R.inT hrl y
  have uv : UserVcpu bst g.Vc s s := UserVcpu.refl _
  have E0 := S1aExitState.user exit ni hWe we hSP
  have E1 := (S1aEntryState.userRegs E0 u).1
  have E2 := (S1aEntryState.userVcpu E1 uv).1
  -- the state after the entry prefix
  set x := rcPre s p.t with hx
  have wx : WritesIn bst y x (UsrAW [] rl p.t) := usr_writes (c := p.t) hta (bl := []) (rl := rl) (by simp) hrl y
  have kx : bL.ksb x = bL.ksb y := wx.1
  have cx : bL.cpu x = bL.cpu y := wx.2.1
  have keep : ∀ b, Aligned b → (∀ i : U64, i.val < 37 → b ≠ Endp.regA p.t i) → bL.mem x b = bL.mem y b := by
    intro b hb h
    refine wx.mem_eq hb ?_
    rintro (⟨q, hq, -⟩ | ⟨q, hq, h'⟩ | h')
    · exact List.not_mem_nil hq
    · exact h _ (hrl q hq) h'
    · exact h _ (by simp [layout.reg.FAULT_IP]) h'
  have far : ∀ b, Aligned b → (b.val < p.t.val + 256 ∨ p.t.val + 552 ≤ b.val) → bL.mem x b = bL.mem y b := fun b hb h =>
    keep b hb (fun i hi e' => by
      have := congrArg UScalar.val e'
      rw [Endp.regA_val hta hi] at this; omega)
  have tw : ∀ (u : U64), TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u = p.t → K.val < 256 ∨ 552 ≤ K.val) →
      bL.mem x (wa u K) = bL.mem y (wa u K) := by
    intro u hu K hK h8 h
    refine far _ (field_aligned hu hK h8) ?_
    have hv := field_val hu hK
    by_cases hut : u = p.t
    · subst hut; have := h rfl; omega
    · have := hu.align; have := hta.align
      have : u.val ≠ p.t.val := fun e' => hut (UScalar.eq_of_val_eq e')
      omega
  -- `RunCtx0` of `t` at `s`, the queue at `x`
  have hTP : TcbPlaced g.H.tcbs := qy.tcbs
  have Rs : RunCtx0 bst g.H.tcbs p.t p.sc p.cp s := by
    refine RunCtx0.userRegs R hTP (usrReg_writes (st := bst) hta hrl y |>.mono fun b hb => ?_)
    obtain ⟨q, hq, e'⟩ := hb
    exact ⟨p.t, htT, q.1, hrl q hq, e'⟩ -- audit:anon-ok (witness of an `∃`, not a record)
  have hxs : x = bL.wr s (Endp.regA p.t layout.reg.FAULT_IP)
      (core.num.U64.wrapping_sub (bL.mem s (regWA p.t layout.reg.NEXT_IP)) 4#u64) := rfl
  have h34i : layout.reg.FAULT_IP.val < 37 := by simp [layout.reg.FAULT_IP]
  have hN : NodePlaced bst g.H.tcbs y (bL.cpu y) := R.placed
  have ndx : ∀ o, bL.nodeAt x (bL.cpu x) o = bL.nodeAt y (bL.cpu y) o := fun o => by rw [cx, nodeAt_of_ksb kx]
  have nkeep : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeAt y (bL.cpu y) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o) :=
    fun o ho h8 => keep _ (nodeAt_aligned hN ho h8) (fun i hi => by
      obtain ⟨K, hK, ek⟩ := regA_field hta hi
      rw [ek]; exact node_ne_field hN ho htT hta hK)
  have nx : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → bL.mem x (bL.nodeA x o) = bL.mem y (bL.nodeA y o) := fun o ho h8 => by
    show bL.mem x (bL.nodeAt x (bL.cpu x) o) = bL.mem y (bL.nodeAt y (bL.cpu y) o)
    rw [ndx]; exact nkeep o ho h8
  have hOld := m.old
  have regs11 : ∀ {u : U64}, u ∈ g.H.tcbs → u = p.t ∨ u = p.r → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val < 256 ∨ 552 ≤ K.val) → bL.mem x (wa u K) = bL.mem y (wa u K) := fun hu _ K hK h8 h =>
    tw _ (hTP _ hu) K hK h8 (fun _ => h)
  have tr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (K.val < 256 ∨ 552 ≤ K.val) → bL.mem x (wa p.t K) = bL.mem y (wa p.t K) :=
    fun K hK h8 h => regs11 htT (Or.inl rfl) K hK h8 h
  have rr : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → bL.mem x (wa p.r K) = bL.mem y (wa p.r K) :=
    fun K hK h8 => tw _ hra K hK h8 (fun h => absurd h.symm hne)
  -- words of the SC, kernel-state, root-CNode and endpoint
  have kb : bL.ksb y = KB := m.ksb
  have c0 : bL.cpu y = 0#u64 := m.cpu0
  have dR := m.dRsc
  have dS := m.dSc
  rw [L.r, L.t, L.rsc, L.cn] at dR
  rw [L.r, L.t, L.sc, L.cn] at dS
  have ksD := m.ksDT
  have ksC := m.ksCD
  rw [L.idl, L.r, L.t, L.cn] at ksD ksC
  have htc : ∀ u ∈ g.H.tcbs, u = bwv (IB : U64).val ∨ u = RT ∨ u = TT := fun u hu => by
    have := m.tcbs u hu
    rwa [L.idl, L.r, L.t] at this
  have G := send_geom_of (H := g.H) kb c0 dR dS ksD ksC htc
  obtain ⟨gO, gE, -⟩ := G
  have ee : e = bwv (UTb + 8192) := m.eAt
  have hE := m.ep
  have outReg : ∀ b : U64, (∀ K : U64, K.val < 4096 → b ≠ wa p.t K) → ∀ i : U64, i.val < 37 → b ≠ Endp.regA p.t i :=
    fun b h i hi e' => by
      obtain ⟨K, hK, ek⟩ := regA_field hta hi
      exact h K hK (e'.trans ek)
  have gx : ∀ b, b = sporA p.rsc ∨ b = maxA p.sc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨
      b = wa (bL.ksb x) layout.ks.DOMAIN_TIME →
      Aligned b ∧ OutsideEpTcb e p.r b ∧ (∀ K : U64, K.val < 4096 → b ≠ wa p.t K) ∧
        (∀ o : U64, o.val < 4288 → b ≠ bL.nodeAt x (bL.cpu x) o) := by
    intro b hb
    rw [L.rsc, L.sc, kx] at hb
    obtain ⟨g1, g2, g3, g4⟩ := gO b hb
    rw [ee, L.r, L.t]
    exact ⟨g1, g2, g3, fun o ho => by rw [ndx]; exact g4 o ho⟩
  have gk : ∀ b, b = sporA p.rsc ∨ b = maxA p.sc ∨ b = wa (bL.ksb x) layout.ks.CUR_DOMAIN ∨
      b = wa (bL.ksb x) layout.ks.DOMAIN_TIME → bL.mem x b = bL.mem y b := fun b hb =>
    keep b (gx b hb).1 (outReg b (gx b hb).2.2.1)
  -- the new SC's words
  have sct := m.dSc.scT
  have scw : ∀ o : U64, o.val < 128 → o.val % 8 = 0 → bL.mem x (wa p.sc o) = bL.mem y (wa p.sc o) := by
    intro o ho h8
    have hf := m.dSc.scFit
    have hv : (wa p.sc o).val = p.sc.val + o.val := by
      rw [core.num.U64.wrapping_add_val_eq, show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
      exact Nat.mod_eq_of_lt (by omega)
    have hal := hOld.scAl
    refine far _ (by unfold Aligned; rw [hv]; omega) ?_
    rw [hv]; omega
  have hhd : bL.rhead x p.sc = 0#u64 := by
    show bL.mem x (headA p.sc) = 0#u64
    unfold headA
    rw [scw _ (by simp [layout.sc.REFILL_HEAD]) (by simp [layout.sc.REFILL_HEAD])]
    exact hOld.scHead
  have hamt : bL.mem x (raA p.sc 0#u64) = p.a0 := by
    have e0 : raA p.sc 0#u64 = wa p.sc 104#u64 := by
      refine UScalar.eq_of_val_eq ?_
      unfold raA rtA layout.sc.REFILLS layout.sc.REFILL_SIZE
      simp [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, U64.size_def, U64.numBits]
    rw [e0, scw 104#u64 (by simp) (by simp), ← e0]
    exact hOld.scR0.2
  have hmax : bL.mem x (maxA p.sc) ≠ 0#u64 := by
    rw [gk _ (Or.inr (Or.inl rfl)), hOld.scMax]; decide
  have cons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64 :=
    (nx _ (by simp [layout.node.CONSUMED]) (by simp [layout.node.CONSUMED])).trans hOld.consumed
  have clk : ClockStill (st := bst) AR1 a x := by
    obtain ⟨a1, hn1⟩ := hclk
    exact ⟨a1, by rw [nx _ (by simp [layout.node.CUR_TIME]) (by simp [layout.node.CUR_TIME])]; exact hn1⟩
  have hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ p.a0.val ∧
      mb.val ≤ p.a0.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val) := by
    intro a1 _ mb hmb
    obtain ⟨mb', hmb', hv⟩ := specEx (Wit2.ar1_minBudget a1)
    rw [hmb] at hmb'
    cases ok_inj_ff hmb'
    rw [cons]
    exact ⟨by simp, by simpa using hmin mb hv⟩
  -- the registers
  have rg : ∀ (r' v : U64), (r', v) ∈ rl → bL.mem x (regWA p.t r') = v := fun r' v h =>
    usr_regRd (c := p.t) hta (bl := []) (rl := rl) hrl hnd h34 y h
  have hcap : obj.Tcb.reg bst p.t x layout.reg.CAP = ok 1002#u64 := by
    rw [tcb_reg_eqA]; exact congrArg ok (rg _ _ (by simp [hrldef, rl11]))
  have hmi : msg.msg_info bst x p.t = ok { label := lb, caps_unwrapped := 0#u64, extra_caps := 0#u64, length := n } := by
    have : obj.Tcb.reg bst p.t x layout.reg.MSG_INFO = ok wi := by
      rw [tcb_reg_eqA]; exact congrArg ok (rg _ _ (by simp [hrldef, rl11]))
    unfold msg.msg_info
    rw [this, bind_ok]
    exact hfw
  have ctxx : RunCtx0 bst g.H.tcbs p.t p.sc p.cp x := hxs ▸ Rs.wrFip _
  have cnT := m.dRsc.cnT
  have cnFit := m.dRsc.cnFit
  have hcpn : p.cp = p.cn := by rw [L.cp, L.cn]
  have e1002 : (mainSlot p.cn 1002#u64).val = p.cn.val + 32 * 1002 := by
    rw [mainSlot_val (by simp; omega) (by simp)]; simp
  have hlk : cspace.lookup_slot bst x p.t 1002#u64 = ok (.Ok { slot := mainSlot p.cn 1002#u64, bits_left := 0#u64 }) :=
    rc_lookupSlot ctxx.cnode (by rw [hcpn]; omega) (by simp) (by rw [hcpn, e1002]; simp)
  have capK : ∀ q : U64, (q.val % 8 = 0 ∧ q.val + 16 ≤ 2 ^ 64 ∧ (q.val + 16 ≤ p.t.val + 256 ∨ p.t.val + 552 ≤ q.val)) →
      capA bst x q = capA bst y q := by
    rintro q ⟨q8, qf, qt⟩
    have v8 : (wa q 8#u64).val = q.val + 8 := by
      rw [core.num.U64.wrapping_add_val_eq, show UScalar.size UScalarTy.U64 = 2 ^ 64 by simp [U64.size_def, U64.numBits]]
      have : (8#u64 : U64).val = 8 := rfl
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
    unfold capA
    rw [far q (by unfold Aligned; omega) (by omega), far (wa q 8#u64) (by unfold Aligned; omega) (by omega)]
  have hc_ : obj.Slot.cap bst (mainSlot p.cn 1002#u64) x = ok (.Endpoint e 0#u64 true true true true) := by
    rw [capA_eq, capK _ ⟨by rw [e1002]; have := hOld.cnAl; omega, by rw [e1002]; omega, by rw [e1002]; omega⟩]
    exact congrArg ok m.slEp
  have hbuf : capA bst x (slotIdx p.t 2#u64) = .Null := by
    have v2 : (slotIdx p.t 2#u64).val = p.t.val + 64 := by rw [slotIdx_valG (by have := hta.fits; simp; omega)]; simp
    have := hta.align
    have := hta.fits
    rw [capK _ ⟨by rw [v2]; omega, by rw [v2]; omega, by rw [v2]; omega⟩]
    exact m.tNoBuf
  have hft : bL.mem x (faultA p.t) = fl4_abi.consts.fault.NullFault := by
    refine (tr 3376#u64 (by simp) (by simp) (by simp)).trans (m.tFault.trans ?_)
    simp [fl4_abi.consts.fault.NullFault]
  -- the endpoint and the receiver
  have epk : ∀ b, b = epHeadA e ∨ b = epTSA e → bL.mem x b = bL.mem y b := by
    intro b hb
    have al := ep_aligned hE
    have hd := hE.disj p.t htT
    refine keep b (by rcases hb with rfl | rfl; exacts [al.1, al.2]) (fun i hi e' => ?_)
    have := congrArg UScalar.val e'
    rw [Endp.regA_val hta hi] at this
    rcases hb with rfl | rfl
    · rw [epHeadA_val] at this; omega
    · rw [epTSA_val hE] at this; omega
  have hW : EpWaiter bst e p.r x :=
    { head := (epk _ (Or.inl rfl)).trans m.wait.head
      tail := (epk _ (Or.inr rfl)).trans m.wait.tail
      next := (rr 3496#u64 (by simp) (by simp)).trans m.wait.next
      prev := (rr 3504#u64 (by simp) (by simp)).trans m.wait.prev
      state := by rw [stA_eq]; exact (rr 3328#u64 (by simp) (by simp)).trans (stA_eq p.r ▸ m.wait.state)
      block := (rr 3336#u64 (by simp) (by simp)).trans m.wait.block
      reply := (rr 3360#u64 (by simp) (by simp)).trans m.wait.reply
      inq := (rr 3592#u64 (by simp) (by simp)).trans m.wait.inq }
  -- the queue invariant at `x`, from the chain at `s`
  obtain ⟨Q1, R1, q1⟩ : ∃ Q1 R1, SchedQueuesInv bst g.H.tcbs g.Cs g.H.omega g.H x Q1 R1 := by
    obtain ⟨⟨Ac, Ub, D⟩, -⟩ := E2
    obtain ⟨⟨Q1, R1, q1⟩, -⟩ := D.ch.blk
    obtain ⟨K, hK, ek⟩ := regA_field hta h34i
    have kv : K.val = 528 := by
      have := Endp.regA_val hta (i := layout.reg.FAULT_IP) h34i
      have h34v : layout.reg.FAULT_IP.val = 34 := by simp [layout.reg.FAULT_IP]
      rw [ek, field_val hta hK, h34v] at this; omega
    refine ⟨Q1, R1, ?_⟩
    rw [hxs, ek]
    exact inv_wr_field q1 htT hK (by omega) (by omega)
  have q10 : Q1 (bL.cpu x) 255#u64 = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro u hu
    have h255 : (255#u64 : U64).val < 256 := by simp
    have hcC : bL.cpu x ∈ g.Cs := by have := q1.cur; exact this
    have huT : u ∈ g.H.tcbs := q1.memT hcC h255 hu
    have iq := q1.inQ _ hcC _ h255 u hu
    have qd := (q1.queued u huT).2 (by rw [iq.1, iq.2]; exact hu)
    have hua := hTP u huT
    have k : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → 552 ≤ K.val → bL.mem x (wa u K) = bL.mem y (wa u K) :=
      fun K hK h8 h => tw u hua K hK h8 (fun _ => Or.inr h)
    have kI : bL.mem x (inqA u) = bL.mem y (inqA u) := k 3592#u64 (by simp) (by simp) (by simp)
    have kA : bL.mem x (affA u) = bL.mem y (affA u) := k 3520#u64 (by simp) (by simp) (by simp)
    have kP : bL.mem x (prioA u) = bL.mem y (prioA u) := k 3448#u64 (by simp) (by simp) (by simp)
    have := (qy.queued u huT).1 (by rw [← kI]; exact qd)
    rw [← kA, ← kP, iq.1, iq.2, cx, q0y] at this
    exact List.not_mem_nil this
  -- step 11
  obtain ⟨b, z, a', step, esys, regsz, mi, bdg, curz, actz, stz, srz, inqr, inqt, rc, eh0, et0, nx0, pv0, ⟨Q2, R2, q2, q2e⟩, wz⟩ :=
    rc_send_step (Kt := {bwv KTb}) (Re := Re) (KLv := fun _ => 1) (n0 := Wit2.ar1_plat.ipa) (ia := (IB : U64).val)
      (ie := (IB : U64).val + 1 * 8192) (K := S2Q) (extra := rcExtra (tcbExt (bwv RRb) mainCf)) (gslot := bwv (RRb + 32 * 53))
      g (s := s) (x := x) (a := a) (Q := Q1) (R := R1) (t := p.t) (tsc := p.sc) (tcn := p.cp) (r := p.r) (osc := p.rsc) (e := e)
      (cptr := 1002#u64) (slot := mainSlot p.cn 1002#u64) (bl := 0#u64) (lb := lb) (n := n) (w := w) (bd := 0#u64)
      (hi := 0#u64) (ti := 0#u64) (amt := p.a0) (rv := true) (cg := true) (cgr := true)
      Rs hxs clk E2 hOld.sc0 hhd hamt hbud hmax q1 q10
      (by rw [gk _ (Or.inr (Or.inr (Or.inr rfl))), kx, hOld.domTime]; exact hOld.domTime0)
      ((tr 3448#u64 (by simp) (by simp) (by simp)).trans m.tPrio)
      (by rw [cx]; exact (tr 3520#u64 (by simp) (by simp) (by simp)).trans m.tAff)
      hcap hmi hn hw hlk hc_ hbuf hft hE hW hrT hne
      ((rr 3464#u64 (by simp) (by simp)).trans m.rSc) hOld.rsc0
      (by rw [gk _ (Or.inl rfl)]; exact hOld.rscSpor)
      (by rw [cx]; exact (rr 3520#u64 (by simp) (by simp)).trans hOld.rAff)
      ((rr 3448#u64 (by simp) (by simp)).trans hOld.rPrio)
      (by
        rw [gk _ (Or.inr (Or.inr (Or.inl rfl))), kx, hOld.curDom]
        exact ((rr 3432#u64 (by simp) (by simp)).trans m.rDom).symm)
      (gx _ (Or.inl rfl)).1 (gx _ (Or.inr (Or.inl rfl))).1 (gx _ (Or.inr (Or.inr (Or.inl rfl)))).1
      (gx _ (Or.inr (Or.inr (Or.inr rfl)))).1
      (fun b hb => ⟨(gx b hb).2.1, (gx b hb).2.2.1, (gx b hb).2.2.2⟩)
      (fun o ho => by rw [ndx, ee]; exact gE o ho)
  have hrun := S1aRunG.next prev ni hWe we hSP u uv (S1aStepG.same step)
  have hexit := S1aStepG.exit Wit2.ar1_total E2 (S1aStepG.same step)
  refine ⟨z, hrun, hexit, ⟨b, a', esys⟩, rc, srz, inqr, ⟨Q2, R2, q2, ?_⟩, regsz, mi, bdg, eh0, et0, wz⟩
  rw [wz.2.1]; exact q2e

end

end Fl4ProofsA64.P3.Wit
