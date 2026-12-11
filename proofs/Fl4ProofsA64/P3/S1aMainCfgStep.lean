import Fl4ProofsA64.P3.S1aMainCfg
import Fl4ProofsA64.P3.S1aRunPre
import Fl4ProofsA64.P1.S1aActEntTcb

/-!
P3 (aarch64, W36 slot 2): **main-line step 5 is one `S1aStepAny.tcb` step** (**`rc_cfgT_step`**): `syscall.syscall.configureT.entryM`, the entry prefix `S1aPre` and the arm `TcbArm.cfg` derived from the step's premises.

Premises: those of `entryM`, plus **[P]** `∃ hPl : ArchPlat AR1, n0 = hPl.ipa` (the constructor's field). The whole list is not shown satisfiable on one state **[V?]**. No [S]/[J]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

set_option maxHeartbeats 1000000 in
/-- **The step-5 entry prefix over the `Configure` arm** (the `hpre` of `rc_cfgT_step` and of `cfg_placeG`). -/
theorem rc_cfg_pre {T : Set U64} {s x : BS} {a : WA}
    {r rsc cn ib t cptr buf bc slot cp0 cp1 cp2 sa0 sa1 sa2 hi amt : U64}
    (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hcn : cn.val + 32 * 8192 ≤ 2 ^ 64) (hcn0 : 0 < cn.val)
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
    (hX1 : bL.mem x (regWA r layout.reg.X1) = 20867#u64) (hX4 : bL.mem x (regWA r layout.reg.X4) = 0#u64)
    (hbuf0 : buf ≠ 0#u64) (hbc : msg.BUF_CAPS = ok bc)
    (g0 : msg.buf_get bst x buf (wa bc 0#u64) = ok cp0) (g1 : msg.buf_get bst x buf (wa bc 1#u64) = ok cp1)
    (g2 : msg.buf_get bst x buf (wa bc 2#u64) = ok cp2)
    (c : cptr.val < 8192) (c0 : cp0.val < 8192) (c1 : cp1.val < 8192) (c2 : cp2.val < 8192)
    (es : slot.val = cn.val + 32 * cptr.val) (s0 : sa0.val = cn.val + 32 * cp0.val) (s1 : sa1.val = cn.val + 32 * cp1.val)
    (s2 : sa2.val = cn.val + 32 * cp2.val)
    (hc : obj.Slot.cap bst slot x = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer bst x false r = ok buf)
    (hN0 : capA bst x (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hN1 : capA bst x (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hN2 : capA bst x (slotIdx t layout.tcb.SLOT_BUFFER) = .Null) :
    S1aPre bst AR1 s a (S1aCapArm bst fun s c => CfgArm bst s c) := by
  have R1 : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  obtain ⟨a1, hn⟩ := clk
  obtain ⟨mb, hmb, -⟩ := specEx (Wit2.ar1_minBudget a1)
  obtain ⟨hcle, hge⟩ := hbud a1 hn mb hmb
  have en : ∀ o, bL.nodeAt s (bL.cpu s) o = bL.nodeA x o := fun o => by
    unfold LawfulStore.nodeA
    rw [hx, LawfulStore.cpu_wr, nodeAt_of_ksb (LawfulStore.ksb_wr _ _ _)]
  refine rc_prefix (h := hi) (amt := amt) (mb := mb) ctx hn (by rw [← hx, en]) (by rw [← hx]; exact hhi)
    (by rw [← hx]; exact hamt) hmb (by rw [← hx, en]; exact hcle) (by rw [← hx, en]; exact hge)
    (fun s2 a2 => S1aCapArm bst (fun s c => CfgArm bst s c) s2 a2) ?_
  rw [← hx]
  intro p hp
  have hcw : bL.curW x = r := R1.cur
  rw [hcw] at hp
  have ep : p = cptr := ok_inj_ff (hp.symm.trans hcap)
  rw [ep]
  obtain ⟨hlk, ⟨ex, hex, -⟩, -⟩ := cfg_lookups (x := x) (r := r) (info := { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 })
    R1.cnode hcn hcn0 hcap c es rfl hbuf0 hbc g0 g1 g2 c0 c1 c2 s0 s1 s2
  refine ⟨{ slot := slot, bits_left := 0#u64 }, t, buf, { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 }, ex, ?_⟩
  rw [hcw]
  exact ⟨hlk, hc, msg_info_cfg x r hX1, hbuf, hex, by simp [fl4_abi.label.TCBConfigure], hN0, hN1, hN2, hX4⟩

set_option maxHeartbeats 1000000 in
theorem rc_cfgT_step {Kt : Set U64} {Re KLv : U64 → Nat} {n0 : U64} {ia ie : Nat} {K : capability.Cap → Prop}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {gslot : U64} (G : S1aG BS) (hP : ∃ hPl : ArchPlat AR1, n0 = hPl.ipa) {T : Set U64} {s x : BS} {a : WA}
    {r rsc cn ib t cptr buf bc slot cp0 cp1 cp2 sa0 sa1 sa2 p rg g d q m w0 w1 v0 v1 hi amt : U64} {cb : capability.Cap}
    (ctx : RunCtx bst T r rsc cn ib s)
    (hx : x = bL.wr s (Endp.regA r layout.reg.FAULT_IP) (core.num.U64.wrapping_sub (bL.mem s (regWA r layout.reg.NEXT_IP)) 4#u64))
    (clk : ClockStill (st := bst) AR1 a x)
    (hhi : bL.rhead x rsc = hi) (hamt : bL.mem x (raA rsc hi) = amt)
    (hbud : BudArchOK a x (fun mb => (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val ≤ amt.val ∧
      mb.val ≤ amt.val - (bL.mem x (bL.nodeA x layout.node.CONSUMED)).val))
    (hrsc0 : rsc ≠ 0#u64) (hca : Aligned (wa rsc layout.sc.REFILL_MAX)) (hrm : bL.mem x (wa rsc layout.sc.REFILL_MAX) ≠ 0#u64)
    (htT : t ∈ T)
    -- layout
    (M : MainDisj bst x r t rsc cn) (sl : Slots3 cn sa0 sa1 slot) (hcn8 : cn.val % 8 = 0) (hcn0 : 0 < cn.val)
    -- the user step's words
    (hcap : obj.Tcb.reg bst r x layout.reg.CAP = ok cptr)
    (hX1 : bL.mem x (regWA r layout.reg.X1) = 20867#u64) (hX2 : bL.mem x (regWA r layout.reg.X2) = 0#u64)
    (hX3 : bL.mem x (regWA r layout.reg.X3) = 0#u64) (hX4 : bL.mem x (regWA r layout.reg.X4) = 0#u64)
    (hbuf0 : buf ≠ 0#u64) (hbc : msg.BUF_CAPS = ok bc)
    (g0 : msg.buf_get bst x buf (wa bc 0#u64) = ok cp0) (g1 : msg.buf_get bst x buf (wa bc 1#u64) = ok cp1)
    (g2 : msg.buf_get bst x buf (wa bc 2#u64) = ok cp2)
    (c : cptr.val < 8192) (c0 : cp0.val < 8192) (c1 : cp1.val < 8192) (c2 : cp2.val < 8192)
    (es : slot.val = cn.val + 32 * cptr.val) (s0 : sa0.val = cn.val + 32 * cp0.val) (s1 : sa1.val = cn.val + 32 * cp1.val)
    (s2 : sa2.val = cn.val + 32 * cp2.val)
    -- persistent facts
    (hc : obj.Slot.cap bst slot x = ok (.Thread t)) (hbuf : msg.lookup_ipc_buffer bst x false r = ok buf)
    (haff0 : bL.mem x (affA t) = bL.cpu x) (hvc : vcpu.bound bst x t = ok 0#u64)
    (hca0 : capA bst x sa0 = .CNode p rg g d) (hca1 : capA bst x sa1 = .Pml4 q true m) (hca2 : capA bst x sa2 = cb)
    (hE0 : capability.Cap.encode (.CNode p rg g d) = ok (w0, w1)) (hE1 : capability.Cap.encode (.Pml4 q true m) = ok (v0, v1))
    (hN0 : capA bst x (slotIdx t layout.tcb.SLOT_CTABLE) = .Null) (hN1 : capA bst x (slotIdx t layout.tcb.SLOT_VTABLE) = .Null)
    (hN2 : capA bst x (slotIdx t layout.tcb.SLOT_BUFFER) = .Null)
    (hcons : bL.mem x (bL.nodeA x layout.node.CONSUMED) = 0#u64) (hts : bL.mem x (stA t) = sched.TS_INACTIVE)
    (hn0 : (nxA bst (bL.wr x (stA r) sched.TS_RESTART) sa0).val = r.val)
    (hn1 : (nxA bst (insSl bst (bL.wr x (stA r) sched.TS_RESTART) (slotIdx t layout.tcb.SLOT_CTABLE) sa0 w0 w1) sa1).val = r.val + 32) :
    ∃ (y : BS) (a' : WA),
      S1aStepAny bst AR1 G.H G.Cs G.OS G.Vc G.Uq G.Pt G.Pp G.Tb G.Hr G.Te Kt G.U G.Lv Re G.bits KLv n0 ia ie K G.Ty extra gslot s y ∧
      syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (CfgTW x r t sa0 sa1 w0 w1 v0 v1) ∧ RunCtx bst T r rsc cn ib y ∧
      -- `Post_cfgT`
      (bL.mem y (slotIdx t layout.tcb.SLOT_CTABLE) = w0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64) = w1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) = sa0) ∧
      (bL.mem y (slotIdx t layout.tcb.SLOT_VTABLE) = v0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64) = v1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) = sa1) ∧
      bL.mem y (wa t 3512#u64) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 := by
  obtain ⟨y, a', hsys, post⟩ := syscall.syscall.configureT.entryM ctx hx clk hhi hamt hbud hrsc0 hca hrm htT M sl hcn8 hcn0 hcap hX1 hX2 hX3 hX4 hbuf0 hbc g0 g1 g2 c c0 c1 c2 es s0 s1 s2 hc hbuf haff0
    hvc hca0 hca1 hca2 hE0 hE1 hN0 hN1 hN2 hcons hts hn0 hn1
  have R1 : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcn : cn.val + 32 * 8192 ≤ 2 ^ 64 := by have := M.cnFit; omega
  have nvm : bL.mem s (stA (bL.curW s)) ≠ sched.TS_RUNNING_VM := by
    rw [ctx.cur, ctx.run]; simp [sched.TS_RUNNING, sched.TS_RUNNING_VM]
  have hpre : S1aPre bst AR1 s a (S1aCapArm bst fun s c => TcbArm bst G.H s c) :=
    (rc_cfg_pre ctx hx clk hhi hamt hbud hcn hcn0 hcap hX1 hX4 hbuf0 hbc g0 g1 g2 c c0 c1 c2 es s0 s1 s2 hc hbuf hN0 hN1 hN2).mono
      fun _ _ h cptr hcp => TcbArm.cfg (h cptr hcp)
  exact ⟨y, a', S1aStepAny.tcb hP (Or.inl ⟨rfl, rfl⟩ : (_ ∧ true = true) ∨ _ ∨ _) nvm hpre hsys, hsys, post⟩

end Fl4ProofsA64.P3
