-- GENERATED from Fl4Proofs/P2/AccessIoKeep.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: the I/O port invocation's write footprint (line p2io)

On the I/O port run `handle_invocation` (and `after_invocation` of `Ok`, which
does nothing) writes only the current thread's register and `STATE` words
(`IoTW t`: TCB offsets 256..3328), and leaves the action `RESUME_CURRENT`:
every `set_thread_state` it runs sets a runnable state (`RESTART` /
`RUNNING`) and then `schedule_tcb` finds the thread schedulable (bound to an
active SC, not in the release queue: facts at the invocation's entry state the
writes cannot change, `SchedOK`), so it never writes `SCHED_ACTION`.

* `IoTW`, `iotw_field`, `iotw_aligned`; `KeepA s0 t x`: `WritesIn s0 x (IoTW t)` and
  the action `RESUME_CURRENT`, `t`'s state `RESTART` / `RUNNING`;
* `KeepA.wr_reg`, `KeepA.wr_st`, `KeepA.sts` (one write each);
* `ioInTail_keepA`, `ioOutTail_keepA`, `ioArm_keepA`;
* `io_inv_keep`: the whole invocation, from a passing `invocation_ok` at the
  same state with no extra caps.

Premises: none (`SchedOK` is a hypothesis, discharged at the path's entry).

AArch64 copy (P2-A64NB): the declarations the NBWait / invocation local paths use; a line `-- a64: not ported`
marks one left out (`xtask/scripts/port_p2_a64.py`).
-/
import Fl4ProofsA64.P2.AccessIoPath
import Fl4ProofsA64.P2.VmRBase  -- a64: `st_val` (P2-A64S)
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- The register and `STATE` words of `t`. -/
def IoTW (t b : U64) : Prop := (∃ r : U64, r.val < 384 ∧ b = regA t r) ∨ b = stA t

-- a64: not ported st_val

theorem iotw_field {t K : U64} (hT : TcbAddr t) (hK : K.val < 4096) (hge : 3328 < K.val) :
    ¬ IoTW t (core.num.U64.wrapping_add t K) := by
  rintro (⟨r, hr, e⟩ | e)
  · have := congrArg UScalar.val e
    rw [tcb_wadd_val hT hK, regA_val hT hr] at this; omega
  · have := congrArg UScalar.val e
    unfold stA at this
    rw [tcb_wadd_val hT hK, tcb_wadd_val hT (by rw [st_val]; omega), st_val] at this; omega

theorem iotw_aligned {t b : U64} (hT : TcbAddr t) (h : IoTW t b) : Aligned b := by
  rcases h with ⟨r, hr, rfl⟩ | rfl
  · obtain ⟨K, hK, e⟩ := regA_eq hT hr
    rw [e]; exact field_aligned hT (by omega) (by omega)
  · unfold stA; exact field_aligned hT (by rw [st_val]; omega) (by rw [st_val])

-- a64: not ported KeepA

/-- The facts at the invocation's entry `s0` that keep `schedule_tcb t` from
writing: `t` the current thread, bound to an active SC, not in the release
queue; the node's words and the SC's `REFILL_MAX` word outside `IoTW t`. -/
structure SchedOK (s0 : S) (t : U64) : Prop where
  tcb : TcbAddr t
  cur : L.curW s0 = t
  sc : L.mem s0 (scA t) ≠ 0#u64
  act : L.rmax s0 (L.mem s0 (scA t)) ≠ 0#u64
  nr : (L.mem s0 (inqA t) &&& sched.Q_RELEASE) = 0#u64
  nd : ∀ o : U64, o.val < 4288 → o.val % 8 = 0 →
    Aligned (L.nodeAt s0 (L.cpu s0) o) ∧ ¬ IoTW t (L.nodeAt s0 (L.cpu s0) o)
  mx : Aligned (maxA (L.mem s0 (scA t))) ∧ ¬ IoTW t (maxA (L.mem s0 (scA t)))

variable {s0 x : S} {t : U64}

-- a64: not ported KeepA.refl

-- a64: not ported KeepA.node

-- a64: not ported KeepA.mem

-- a64: not ported KeepA.cur

-- a64: not ported KeepA.wr

-- a64: not ported KeepA.wr_reg

-- a64: not ported KeepA.sts

-- a64: not ported rB384, rM384, rR384

-- a64: not ported ioInTail_keepA

-- a64: not ported ioOutTail_keepA

-- a64: not ported ioArm_keepA

-- a64: not ported io_inv_keep

/-- A word `K` (3328 < K < 4096) of any TCB `h` is not in `IoTW t`. -/
theorem iotw_tcb {t h K : U64} (hT : TcbAddr t) (hh : TcbAddr h) (hK : K.val < 4096) (hge : 3328 < K.val) :
    ¬ IoTW t (core.num.U64.wrapping_add h K) := by
  have a1 := hT.align; have a2 := hh.align
  rintro (⟨r, hr, e⟩ | e)
  · have := congrArg UScalar.val e
    rw [tcb_wadd_val hh hK, regA_val hT hr] at this; omega
  · have := congrArg UScalar.val e
    unfold stA at this
    rw [tcb_wadd_val hh hK, tcb_wadd_val hT (by rw [st_val]; omega), st_val] at this; omega

/-- The queue heads `finish` reads, outside `IoTW t` (at the invocation's
entry `s0`): the earliest timer and the release head are TCBs, and the
release head's SC head words are aligned and outside `IoTW t`. -/
structure QOK (s0 : S) (t : U64) : Prop where
  tm : L.mem s0 (tmA (L := L) s0) ≠ 0#u64 → TcbAddr (L.mem s0 (tmA (L := L) s0))
  rh : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 → TcbAddr (L.mem s0 (rhA (L := L) s0))
  hd : L.mem s0 (rhA (L := L) s0) ≠ 0#u64 →
    Aligned (headA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))) ∧
      ¬ IoTW t (headA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))) ∧
    Aligned (rtA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))
      (L.rhead s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0)))))) ∧
      ¬ IoTW t (rtA (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))
        (L.rhead s0 (L.mem s0 (scA (L.mem s0 (rhA (L := L) s0))))))

-- a64: not ported KeepA.nd

-- a64: not ported KeepA.fin

end

end Fl4ProofsA64.P2.PathObl
