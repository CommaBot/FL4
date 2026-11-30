-- GENERATED from Fl4Proofs/P2/AccessVmMv.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2: `PathObl.move` for the accepted VM-fault local path (line p2e, VM paths)

`vm_move`: an accepted run of `syscall.handle_vm_fault_local` passes `StepOK` at every write (the
run on `mguard st (StepOK …)` ends as the real one), as `io_move` for the I/O port path
(`P2/AccessIoMv.lean`). The VM-fault chain (`AccessVmF` … `AccessVmTail`, `vm_accG`) is stated for
any store answering `IoRS K Locks s` words as `st` (`GRd`), the `VmWd` words of `IoWS K Locks s` as
`st` (`hW`), and the `STATE` writes of homed threads with the values `INACTIVE` / `RUNNING` /
`BLOCKED_ON_REPLY` as `st` (`VmSW`). Here it runs on p2sl's checked store `gd st IoRS (PW …)`
(`P2/MoveSl.lean`):

* `vmWd_notDecW`: a `VmWd` word (node, endpoint / reply object, TCB word off the deciding offsets,
  SC word other than offset 16) is not `DecW`, so `PW` lets every state write it with any value
  (`wall_nondec`);
* `vm_acc_gd`: the `STATE` writes are `PW`-writes (`gd_write_state`): the thread is homed here and
  queued at the entry only on a held lock (`VmSW`'s hypotheses: the handler is queued on the fault
  endpoint, whose lock `local_vm_fault` holds; the faulting thread is `RUNNING` / `RESTART`), and none
  of the three values is a queued state; so the accepted run on `gd` ends as the real run (`vm_accG`);
* `vm_move`: by `run_gd_mguard`; `vm_pathObl_mv`: `vm_pathObl` with `hmv` discharged.

AArch64 copy: `vmWd_notDecW` only; `vm_acc_gd`, `vm_move` and `vm_pathObl_mv` are AArch64's own
(`P2/AccessVmObl.lean`, over AArch64's `VmPre` / `VmRS` / `VmWS`).

Premises: `RegionOK` [J], `UserOK` [J] of the layout; `VmPre`'s (`P2/AccessVmObl.lean`); `hp` [P]
(`IsProg`: the body is the tree `p`); `hmA` [J]: `ko`'s memory `m0` agrees with the entry state on
every TCB's `AFFINITY` (gate-owned, as p2sl's `move_of_gd` and `io_move`).
-/
import Fl4ProofsA64.P2.AccessVmTail  -- a64: x86_64 P2.AccessVmObl
import Fl4ProofsA64.P2.MoveSl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout own RegionOK fld region oAFFINITY)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω U Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **A `VmWd` word decides no owner** (`DecW` is the deciding TCB words, slots, notification
words 24 and SC words 16, each in its own region). -/
theorem vmWd_notDecW (hK : RegionOK K) {b : U64} (h : VmWd K b) : ¬ OwnMap.DecW K b := by
  rintro (⟨t, off, ht, ho, rfl⟩ | hs | ⟨p, hp, rfl⟩ | ⟨q, x, hx, rfl⟩)
  · obtain ⟨hr, hv⟩ := hK.tcb t ht off ho.reg
    rcases h with ⟨c, h⟩ | ⟨p, h⟩ | ⟨t', h, h1, h2, h3, h4, h5⟩ | ⟨p, h, -⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h
      cases h
      rcases ho with e | e | e | e | e <;> subst e <;>
        simp only [OwnMap.oAFF_val, OwnMap.oSTATE_val, OwnMap.oBOBJ_val, OwnMap.oDL_val, OwnMap.oHT_val] at hv <;>
        omega
    · rw [hr] at h; cases h
  · have hr := hK.slot b hs
    rcases h with ⟨c, h⟩ | ⟨p, h⟩ | ⟨t', h, -⟩ | ⟨p, h, -⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
  · have hr := (hK.ntfn p hp).1
    rcases h with ⟨c, h⟩ | ⟨p', h⟩ | ⟨t', h, -⟩ | ⟨p', h, -⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
  · obtain ⟨hr, hv⟩ := hK.scw q x hx
    rcases h with ⟨c, h⟩ | ⟨p, h⟩ | ⟨t', h, -⟩ | ⟨p, h, h16⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h
    · rw [hr] at h
      cases h
      exact h16 hv

-- a64: dropped vm_acc_gd (AArch64 body differs)

-- a64: dropped vm_move (AArch64 body differs)

-- a64: dropped vm_pathObl_mv (AArch64 body differs)

end

end Fl4ProofsA64.P2.PathObl
