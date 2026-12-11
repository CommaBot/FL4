import Fl4ProofsA64.P3.S1aCfgTOkA
import Fl4ProofsA64.P3.S1aMainStep5

/-!
P3 (aarch64, W36 slot 2): **main-line step 5 with the lookup, message-word, alignment and disjointness premises discharged**: `syscall.syscall.configureT.entryV` applied to `cfgDisj`, `cfg_lookups`,
`msg_info_cfg`, `syscall_arg_zero`, `cfg_align`, `al_slot`.
**`syscall.syscall.configureT.entryM`**. What stays a hypothesis:
* persistent facts (`MainInv`): `hc` (the slot holds `t`'s Thread cap), `hbuf` (the caller's IPC buffer), the source and old slots (`hca0`–`hca2`, `hN0`–`hN2`), `haff0`, `hvc`, `hts`, `hcons`, the successor words `hn0`, `hn1`,
  and the clock / budget premises (`clk`, `hbud`, `hrsc0`, `hca`, `hrm`, `htT`);
* the user step's words: `hcap` (`X0`), `hX1`–`hX4`, the three cptr words of the IPC buffer (`g0`–`g2`);
* the layout: `MainDisj`, `Slots3`, `hcn8`, `hcn0` (all hold on `w1`, `S1aMainWit`).
Satisfiability of the whole premise list on one concrete state is not shown here **[V?]** (it is the main-line run's job). No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

theorem syscall.syscall.configureT.entryM {T : Set U64} {s x : BS} {a : WA}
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
    ∃ (y : BS) (a' : WA), syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (CfgTW x r t sa0 sa1 w0 w1 v0 v1) ∧ RunCtx bst T r rsc cn ib y ∧
      -- `Post_cfgT`
      (bL.mem y (slotIdx t layout.tcb.SLOT_CTABLE) = w0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 8#u64) = w1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_CTABLE) 16#u64) = sa0) ∧
      (bL.mem y (slotIdx t layout.tcb.SLOT_VTABLE) = v0 ∧ bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 8#u64) = v1 ∧
        bL.mem y (wa (slotIdx t layout.tcb.SLOT_VTABLE) 16#u64) = sa1) ∧
      bL.mem y (wa t 3512#u64) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 := by
  have ctxx : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcn : cn.val + 32 * 8192 ≤ 2 ^ 64 := by have := M.cnFit; omega
  have hne : t ≠ r := fun e => M.trne (congrArg UScalar.val e)
  obtain ⟨hlk, ⟨ex, hex, hexv⟩, h0, h1, h2⟩ := cfg_lookups (x := x) (r := r) (info := { label := 5#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 3#u64 })
    ctxx.cnode hcn hcn0 hcap c es rfl hbuf0 hbc g0 g1 g2 c0 c1 c2 s0 s1 s2
  obtain ⟨ha0, ha1, ha2⟩ := syscall_arg_zero (st := bst) x r buf hX2 hX3 hX4
  obtain ⟨aD1, aD2, aD3, aT, aX0, aX1⟩ := cfg_align M hn0 hn1
  obtain ⟨hrd1, hrd2, hrd3, hnode, hrun, hSt, hfoot, hq1, hq2, hqT, hstT⟩ := cfgDisj M sl hn0 hn1
  exact syscall.syscall.configureT.entryV ctx hx clk hhi hamt hbud hrsc0 hca hrm htT M.tt hne hcap (msg_info_cfg x r hX1) hlk hc hbuf
    hex hexv h0 h1 h2 haff0 hvc ha0 ha1 ha2 hca0 hca1 hca2 hE0 hE1 hN0 hN1 hN2 aD1 aD2 aD3 (al_slot hcn8 s0) (al_slot hcn8 s1)
    (al_slot hcn8 es) aT (fun _ => aX0) (fun _ => aX1) hrd1 hrd2 hrd3 hnode hrun hSt hfoot hcons hq1 hq2 hqT hstT hts

end Fl4ProofsA64.P3
