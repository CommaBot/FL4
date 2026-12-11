import Fl4ProofsA64.P3.S1aMainSsp
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P1.S1aActEntTcb

/-!
P3 (aarch64, W36 slot 2): **main-line step 4 is one `S1aStepAny.tcb` step** (**`rc_sspT_step`**): `syscall.syscall.setSchedParams.entryM`, the entry prefix `S1aPre` and the arm `TcbArm.ssp` derived from the step's premises.
The arm's `[S]` tail facts are proved here at the step's state: `NullOrEp` from the empty fault-handler slot, `SnMcp` from the MCP words (`snMcp_of`).

Premises: those of `entryM`, the MCP words of a list holding every TCB, and **[P]** `∃ hPl : ArchPlat AR1, n0 = hPl.ipa` (the constructor's field). The whole list is not shown satisfiable on one state **[V?]**. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 1000000 in
theorem rc_sspT_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (G : S1aG BS) (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) {T : Set U64} {s x : BS} {a : WA} {r rsc cn ib t c0 sc n cptr buf mcp m slot sa0 sa1 sa2 hi amt : U64}
    {bc cp0 cp1 cp2 : U64} (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hrsc0 : rsc ≠ 0#u64) (hca : Aligned (wa rsc layout.sc.REFILL_MAX)) (hrm : bL.mem x (wa rsc layout.sc.REFILL_MAX) ≠ 0#u64)
    (htT : t ∈ T)     (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
            (hc : obj.Slot.cap bst slot x = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer bst x false r = ok buf)
        (haff0 : bL.mem x (affA t) = bL.cpu x) (hvc : vcpu.bound bst x t = ok 0#u64)
        (hca0 : obj.Slot.cap bst sa0 x = ok (.Thread r)) (hca1 : obj.Slot.cap bst sa1 x = ok (.SchedContext sc c0))
    (hca2 : obj.Slot.cap bst sa2 x = ok .Null) (hm : obj.Tcb.mcp bst r x = ok m) (hmc : ¬ mcp > m)
    (hpc : ¬ (255#u64 : U64) > m) (hts : bL.mem x (stA t) = sched.TS_INACTIVE) (hs0 : bL.mem x (scA t) = 0#u64)
    (hsctcb : bL.mem x (scTcbA sc) = 0#u64) (hsc0 : sc ≠ 0#u64) (ht0 : t ≠ 0#u64)
    (hfh : capA bst x (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) = .Null)
    (hcore : bL.mem x (scCoreA sc) = bL.cpu x) (hsp : bL.mem x (sporA sc) = 0#u64) (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64)
    -- layout
    (M : MainDisj bst x r t rsc cn) (N : MainDisj bst x r t sc cn) (dsc : sc.val + 128 ≤ rsc.val ∨ rsc.val + 128 ≤ sc.val)
    (asc : sc.val % 8 = 0) (hcn0 : 0 < cn.val)
    -- the user step's words
    (hX1 : bL.mem x (regWA r layout.reg.X1) = 33154#u64) (hX2 : bL.mem x (regWA r layout.reg.X2) = mcp)
    (hX3 : bL.mem x (regWA r layout.reg.X3) = 255#u64) (hbuf0 : buf ≠ 0#u64) (hbc : msg.BUF_CAPS = ok bc)
    (g0 : msg.buf_get bst x buf (wa bc 0#u64) = ok cp0) (g1 : msg.buf_get bst x buf (wa bc 1#u64) = ok cp1)
    (g2 : msg.buf_get bst x buf (wa bc 2#u64) = ok cp2)
    (c : cptr.val < 8192) (k0 : cp0.val < 8192) (k1 : cp1.val < 8192) (k2 : cp2.val < 8192)
    (es : slot.val = cn.val + 32 * cptr.val) (s0 : sa0.val = cn.val + 32 * cp0.val) (s1 : sa1.val = cn.val + 32 * cp1.val)
    (s2 : sa2.val = cn.val + 32 * cp2.val)
    -- every TCB's MCP (`SnMcp`, from a list holding every TCB)
    (ys : List U64) (hys : ∀ y ∈ G.H.tcbs, y ∈ ys) (hmw : ∀ y ∈ ys, (bL.mem x (wa y 3440#u64)).val < 256) :
    ∃ (y : BS) (a' : WA),
      S1aStepAny bst AR1 G.H G.Cs G.OS G.Vc G.Uq G.Pt G.Pp G.Tb G.Hr G.Te Kt G.U G.Lv Re G.bits KLv n0 ia ie K G.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (SspW x r t sc mcp) ∧ RunCtx bst T r rsc cn ib y ∧ bL.mem y (wa t 3440#u64) = mcp ∧
      bL.mem y (prioA t) = 255#u64 ∧ bL.mem y (scA t) = sc ∧ bL.mem y (scTcbA sc) = t ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE := by
  obtain ⟨y, a', hsys, post⟩ := syscall.syscall.setSchedParams.entryM (n := n) ctx hx clk hhi hamt hbud hrsc0 hca hrm htT hcap hc hbuf haff0 hvc hca0 hca1 hca2 hm hmc hpc hts hs0 hsctcb hsc0 ht0 hfh hcore hsp hcons M N
    dsc asc hcn0 hX1 hX2 hX3 hbuf0 hbc g0 g1 g2 c k0 k1 k2 es s0 s1 s2
  have R1 : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcn : cn.val + 32 * 8192 ≤ 2 ^ 64 := by have := M.cnFit; omega
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [ctx.cur, ctx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => TcbArm bst G.H s c) := by
    obtain ⟨a1, hn⟩ := clk
    obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
    obtain ⟨hcle, hge⟩ := hbud a1 hn mb hmb
    have en : ∀ o, bL.nodeAt s (bL.cpu s) o = bL.nodeA x o := fun o => by
      unfold LawfulStore.nodeA
      rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
    refine rc_prefix (h := hi) (amt := amt) (mb := mb) ctx hn (by rw [← hx, en]) (by rw [← hx]; exact hhi)
      (by rw [← hx]; exact hamt) hmb (by rw [← hx, en]; exact hcle) (by rw [← hx, en]; exact hge)
      (fun s2 a2 => S1aCapArm bst (fun s c => TcbArm bst G.H s c) s2 a2) ?_
    rw [← hx]
    intro p hp
    have hcw : bL.curW x = r := R1.cur
    rw [hcw] at hp
    have ep : p = cptr := ok_inj_ff (hp.symm.trans hcap)
    rw [ep]
    obtain ⟨hlk, ⟨ex, hex, -⟩, -⟩ := cfg_lookups (x := x) (r := r) (info := { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 })
      R1.cnode hcn hcn0 hcap c es rfl hbuf0 hbc g0 g1 g2 k0 k1 k2 s0 s1 s2
    refine TcbArm.ssp ⟨{ slot := slot, bits_left := 0#u64 }, t, buf, { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 }, ex, ?_⟩
    rw [hcw]
    exact ⟨hlk, hc, msg_info_ssp x r hX1, hbuf, hex, by simp [fl4_abi.label.TCBSetSchedParams], by rw [hfh]; exact Or.inl rfl,
      snMcp_of ys hys hmw⟩
  exact ⟨y, a', S1aStepAny.tcb hP (Or.inl ⟨rfl, rfl⟩ : (_ ∧ true = true) ∨ _ ∨ _) nvm hpre hsys, hsys, post⟩

end Fl4ProofsA64.P3
