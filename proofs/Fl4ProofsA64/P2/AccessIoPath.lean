-- GENERATED from Fl4Proofs/P2/AccessIoPath.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the accepted I/O port local path on the guarded store (line p2io)

`syscall.handle_ioport_local.guard_acc`: an accepted run of the I/O port
local path (`true`) on `guard st R W` ends exactly as the real run, given the
words each step touches, stated where the step runs (run-relative):

* at the entry state: the node's words (read and written), the current
  thread's `MSG_INFO`, flags, `NEXT_IP` (read) and `FAULT_IP` (written);
* after the prefix (`FAULT_IP` write, `update_timestamp`), `IoMid`: the
  current thread's `CAP`, `YIELD_TO`, `MSG_INFO`, `R10`, its CSpace walk
  (`invocation_ok.guard` / `handle_invocation.guard_io`'s premises), the
  current SC's head refill, `schedulable_here`'s words, the I/O port arm's
  words (`IoK`), and the facts `guard_io` uses (`msg_info`, current thread);
* after the invocation, `FinOK`: `finish.guard_resume`'s premises (nothing
  due, action `RESUME_CURRENT`, the switch / interrupt / activate / vcpu
  steps), with the entry's kernel base and core.

The two arms (`SysSend`, `SysCall`) are the same term `ioTail`
(`handle_ioport_local_eq`, by `rfl` on the real store's definition only).

Generic over the Arch instance. Premises: none (the hypotheses are the
run-relative sets, discharged in the I/O port obligation).

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoFin
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} {R W : U64 → Prop} {gS : machine.Store S} [GRd gS st R] [GWr gS st W]
  [L : LawfulStore st]

-- a64: not ported ioTail

-- a64: not ported handle_ioport_local_eq

/-- The words the steps between the prefix and the invocation touch, at the
post-prefix state `s2` (entry `s`, current thread `t`, `cptr` its `CAP`; `C` the
CNodes the CSpace walk may enter, `sl` the thread's CTABLE slot). -/
structure IoMid (R W : U64 → Prop) (s s2 : S) (t : U64) (info : msginfo.MessageInfo) (cptr : U64)
    (C : U64 → U64 → Prop) (sl : U64) : Prop where
  k : L.ksb s2 = L.ksb s
  c : L.cpu s2 = L.cpu s
  cur : L.curW s2 = t
  mi : msg.msg_info st s2 t = ok info
  rmi : R (regA t layout.reg.MSG_INFO)
  r10 : R (regA t layout.reg.X2)
  cap : R (regA t layout.reg.CAP)
  yld : R (core.num.U64.wrapping_add t 3472#u64)
  hsl : obj.Tcb.slot t layout.tcb.SLOT_CTABLE = ok sl
  hR0 : R sl
  hR8 : R (core.num.U64.wrapping_add sl 8#u64)
  hRc : WalkRc (st := st) R s2 C
  hcl : WalkCl (st := st) s2 C
  hroot : ∀ p r gs g, obj.Slot.cap st sl s2 = ok (.CNode p r gs g) → C p r
  hRf : ∀ x f l z, cspace.lookup_slot st s2 t cptr = ok (.Ok x) → obj.Slot.cap st x.slot s2 = ok (.IoPort f l z) →
    R x.slot ∧ R (core.num.U64.wrapping_add x.slot 8#u64)
  rh : RdHead (L := L) R s2 (L.cscW s2)
  td : L.mem s2 (tmA (L := L) s2) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem s2 (tmA (L := L) s2)) 3528#u64)
  rs : L.mem s2 (rhA (L := L) s2) ≠ 0#u64 → R (scA (L.mem s2 (rhA (L := L) s2))) ∧
    RdHead (L := L) R s2 (L.mem s2 (scA (L.mem s2 (rhA (L := L) s2))))
  dt : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.DOMAIN_TIME)
  cd : R (core.num.U64.wrapping_add (L.ksb s2) layout.ks.CUR_DOMAIN)
  af : R (affA t)
  dom : R (core.num.U64.wrapping_add t 3432#u64)
  iok : IoK (L := L) R W s2 t

-- a64: not ported IoMid.hRfT

/-- `finish.guard_resume`'s premises at the post-invocation state `s3`, with
the entry's kernel base and core. -/
structure FinOK {A : Type} (gS : machine.Store S) (R W : U64 → Prop) (ar : machine.Arch A) (s s3 : S) (a3 : A) : Prop where
  k : L.ksb s3 = L.ksb s
  c : L.cpu s3 = L.cpu s
  nd : NoDue (L := L) s3
  td : L.mem s3 (tmA (L := L) s3) ≠ 0#u64 →
    R (core.num.U64.wrapping_add (L.mem s3 (tmA (L := L) s3)) 3528#u64)
  rs : L.mem s3 (rhA (L := L) s3) ≠ 0#u64 → R (scA (L.mem s3 (rhA (L := L) s3))) ∧
    RdHead (L := L) R s3 (L.mem s3 (scA (L.mem s3 (rhA (L := L) s3))))
  ha : L.actionW s3 = sched.ACTION_RESUME_CURRENT
  hsw : ∀ s4, sched.set_action st s3 sched.ACTION_RESUME_CURRENT = ok s4 →
    sched.switch_sched_context gS ar s4 a3 = sched.switch_sched_context st ar s4 a3
  hfr : ∀ s4 s5 a4, sched.set_action st s3 sched.ACTION_RESUME_CURRENT = ok s4 →
    sched.switch_sched_context st ar s4 a3 = ok (s5, a4) →
    L.ksb s5 = L.ksb s3 ∧ L.cpu s5 = L.cpu s3 ∧
    (L.mem s5 (L.nodeAt s5 (L.cpu s5) layout.node.REPROGRAM) ≠ 0#u64 →
      sched.set_next_interrupt gS ar s5 a4 = sched.set_next_interrupt st ar s5 a4 ∧
      ∀ s7 a5, sched.set_next_interrupt st ar s5 a4 = ok (s7, a5) → L.ksb s7 = L.ksb s3 ∧ L.cpu s7 = L.cpu s3)
  hact : ∀ s1 a1, sched.schedule st ar s3 a3 = ok (s1, a1) →
    sched.activate_thread gS ar s1 a1 = sched.activate_thread st ar s1 a1
  hvc : ∀ s1 a1 s2 a2, sched.schedule st ar s3 a3 = ok (s1, a1) →
    sched.activate_thread st ar s1 a1 = ok (s2, a2) →
    R (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) ∧ R (stA (L.curW s2)) ∧
      L.mem s2 (stA (L.curW s2)) = sched.TS_RUNNING

-- a64: not ported ioTail.guard

-- a64: not ported syscall.handle_ioport_local.guard_acc

end

end Fl4ProofsA64.P2.PathObl
