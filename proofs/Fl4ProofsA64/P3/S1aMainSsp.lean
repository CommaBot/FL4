import Fl4ProofsA64.P3.S1aSspOkA
import Fl4ProofsA64.P3.S1aMainStep4

/-!
P3 (aarch64, W36 slot 2): **main-line step 4 with the lookup, message-word and disjointness premises discharged**: `syscall.syscall.setSchedParams.entryV` applied to `sspDisj`, `cfg_lookups`,
`msg_info_ssp`, `syscall_arg_ssp`. **`syscall.syscall.setSchedParams.entryM`**. What stays a hypothesis: the persistent facts (`MainInv`: the caps, the TCB / SC words, `hm hmc hpc`, `hcons`, the clock / budget premises),
the user step's words (`hcap`, `X1`-`X3`, the three cptr words of the IPC buffer) and the layout (two instances of `MainDisj`, `sc`/`rsc` disjoint and `sc` aligned, `0 < cn`).
Satisfiability of the whole premise list on one concrete state is not shown here **[V?]**. No [S]/[J]/[W]. New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit Fl4ProofsA64.P3.Wit
open Fl4ProofsA64.P3.Wit2 (WA AR1)

local notation "wa" => core.num.U64.wrapping_add

theorem syscall.syscall.setSchedParams.entryM {T : Set U64} {s x : BS} {a : WA} {r rsc cn ib t c0 sc n cptr buf mcp m slot sa0 sa1 sa2 hi amt : U64}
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
    (s2 : sa2.val = cn.val + 32 * cp2.val) :

    ∃ (y : BS) (a' : WA), syscall.syscall bst AR1 s a fl4_abi.syscall.SysSend false = ok (false, y, a') ∧
      WritesIn bst x y (SspW x r t sc mcp) ∧ RunCtx bst T r rsc cn ib y ∧ bL.mem y (wa t 3440#u64) = mcp ∧
      bL.mem y (prioA t) = 255#u64 ∧ bL.mem y (scA t) = sc ∧ bL.mem y (scTcbA sc) = t ∧
      bL.mem y (bL.nodeAt x (bL.cpu x) layout.node.CONSUMED) = 0#u64 ∧ bL.mem y (stA t) = sched.TS_INACTIVE := by
  have ctxx : RunCtx bst T r rsc cn ib x := hx ▸ ctx.wrFip _
  have hcn : cn.val + 32 * 8192 ≤ 2 ^ 64 := by have := M.cnFit; omega
  have hne : t ≠ r := fun e => M.trne (congrArg UScalar.val e)
  obtain ⟨hlk, ⟨ex, hex, hexv⟩, h0, h1, h2⟩ := cfg_lookups (x := x) (r := r) (info := { label := 8#u64, caps_unwrapped := 0#u64, extra_caps := 3#u64, length := 2#u64 })
    ctxx.cnode hcn hcn0 hcap c es rfl hbuf0 hbc g0 g1 g2 k0 k1 k2 s0 s1 s2
  obtain ⟨ha0, ha1⟩ := syscall_arg_ssp (st := bst) x r buf mcp hX2 hX3
  obtain ⟨hOut, hRS, hNS, hCT, hCR, hCS, hfoot, haT, haC, haP, hscb⟩ := sspDisj M N dsc asc
  exact syscall.syscall.setSchedParams.entryV (n := n) ctx hx clk hhi hamt hbud hrsc0 hca hrm htT M.tt hne hcap (msg_info_ssp x r hX1) hlk hc hbuf hex hexv h0 h1 h2 haff0 hvc ha0 ha1 hca0 hca1 hca2 hm hmc hpc hts hs0
    hsctcb hsc0 ht0 hfh hcore hsp hscb haT haC haP hOut hRS hNS hCT hCR hCS hfoot hcons

end Fl4ProofsA64.P3
