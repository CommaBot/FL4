-- GENERATED from Fl4Proofs/P2/InvCMOnce.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line slhuf, gen 10): the Copy / Mint path's program premise (`IsProgOn`, `NoZero`, `ReadOnce`)

On top of hpzg gen 6's pruned body (`P2/InvProgSrc.lean`: `decCNG`, the CNode arm of `decode_invocation`, which
covers every `cnode.decode` label, Copy and Mint among them; trees `R.invBodyG`, `P2/ProgGenCd*.lean`):

* `IsProgOn` / `NoZero`: hpzg's `inv_isProgOn` (side condition `hSC : InvSlotCN` [J], the plan's slot holds a
  CNode cap: a Copy / Mint invocation is on a CNode cap as a Delete one is, so no other side condition is
  needed) and `inv_noZero`; `IsProgOn` carried to `InvCMRS`'s alternatives by `IsProgOn.mono` / `altOf_cm_io`.
  `InvRoW` (declining entries): hpzg's `invRoW_of` (`hSeen` [J]).
* `InvCMRoAccW` (accepting entries) in three steps:
  - `invCMRoAccW_of_ent`: at an alternative from the entry (`SlOnceL.once_agree`: the accepted run on
    `guard st (InvCMRS s) (InvCMWS s)` (`hacc`) reads the same words with the same values at `s` and `s'`);
  - **`invCM_entOnce`**: at the entry, the walk of `R.invBodyG` (current thread, `MSG_INFO`, flags, the label
    check, `NEXT_IP`, the `FAULT_IP` write, `update_timestamp`, `cur_sc`, `action`, `yield_to`, `consumed`,
    `sufficient`, `schedulable_here`, `still_holds`, the IPC buffer lookup, the length, the invoked slot's cap):
    every read is an `IoRS s` word (no user word), so nothing racy, the touched set stays empty, and `Once`
    reduces to `Once` of the decode onward (`invCMRest`) from the post-check state;
  - the decode onward is the premise **`InvCMDecOnceW`** [W]: `decCNG` → `cnode.decode` → `decode_copy` →
    `copied_cap` (user reads `buf + 40`, Mint also `buf + 48`), `invPostG` (`reply_error`: user read `buf + 56`
    after writes of the error MRs, at most up to `buf + 40`), `after_invocation`, `finish`.
* **`inv_pathsKCM2`** (and `_startAt`): `inv_pathsKCM` with `hpz` discharged up to `InvCMDecOnceW`, and `hdec` /
  `hra` from stpost's `invDecW_of` / `invRaW_of` (as `inv_pathsKD`).

Why the decode onward is left: its walk needs a guard lemma for each call of the Copy / Mint decode block
(`lookup_target_slot`, `ensure_empty_slot`, `lookup_source_slot`, `derive_cap`, `insert_with_cap`,
`reply_error`; none exists on this base), the same lemmas `InvCMBlkW` needs (`P2/InvCM.lean`); with them the walk is
`once_gstep` per call plus the three user reads.

Premises (tagged in their docstrings): `InvCMDecOnceW` [W]; passed through: `hSC` [J], `hSeen` [J], `hps` [J],
`hacc` [W] (`invCMAccW_of` ← `InvCMBlkW` [W]), `hmv` [W], `huf` [J], `hm` [P].

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 8, `xtask/scripts/port_p2_a64.py`): `invCM_hmidR` only, as `invCM_hmidR` over the rule-8-tagged
`IoRSR` (`IoPre.midR`, `P2/InvDelPteIoR.lean`).
-/
import Fl4ProofsA64.P2.InvCM
import Fl4ProofsA64.P2.InvLPG
import Fl4ProofsA64.P2.InvDelPteIoR  -- a64: x86_64 P2.IoOnce
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField oAFFINITY)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

/-! ## The premises -/

section prem
variable {S : Type}

-- a64: not ported invCMRest


end prem

section prem2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported InvCMRoEntW

-- a64: not ported InvCMDecOnceW

end prem2

/-! ## From the entry to the alternatives -/

section agree
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A} {number : I64} {p : localinv.Plan}

-- a64: not ported invCMRoAccW_of_ent

end agree

/-! ## The walk at the entry -/

section walk
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop}
variable {A : Type} {ar : machine.Arch A}

/-- **The post-prefix facts of an accepted run** (`InvMid` for `IoRS s`), as in `inv_acc_gen`. -/
theorem invCM_hmidR (hA : P0.ArchTotal ar) {number : I64} {p : localinv.Plan} {s s' : S} {a a' : A}
    (P : IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (h : syscall.handle_invocation_local st ar s a number p = ok (true, s', a')) :
    ∀ info nx s1 s2 a1, msg.msg_info st s (L.curW s) = ok info →
      obj.Tcb.reg st (L.curW s) s layout.reg.NEXT_IP = ok nx →
      obj.Tcb.set_reg st (L.curW s) s layout.reg.FAULT_IP (core.num.U64.wrapping_sub nx 4#u64) = ok s1 →
      sched.update_timestamp st ar s1 a = ok (s2, a1) →
      InvMid (L := L) (IoRSR st K Locks s) s s2 (L.curW s) := by
  obtain ⟨info, -, -, -, ht⟩ := handle_inv_inv h
  obtain ⟨nx0, s10, s20, a10, -, -, es10, eu0, -, -, -, hh0, -⟩ := invTail_inv ht
  have hsc2 := (here_facts hh0).sc
  have w := prefix_writes ar hA P.tp P.np P.cT es10 eu0
  have e1 : L.mem s20 (scA (L.curW s)) = L.mem s (scA (L.curW s)) :=
    w.2.2 _ (field_aligned P.tA (by simp) (by simp)) (preW_tcb P.tA P.np P.cT (K := 3464#u64) (by simp) (by simp))
  have hsc0 : L.mem s (scA (L.curW s)) = L.cscW s := (P.hcsc (by rw [← e1]; exact hsc2)).symm
  obtain ⟨C, hroot, hcl, hC⟩ := P.walk
  obtain ⟨⟨Q, Rq, hq⟩, hbd, ⟨hO, -, hX⟩, -, hS⟩ := P.bxi
  have hd : ∀ {c : U64}, c ∈ Scs → OutsideObjs st T Cs s (headA c) := fun {c} hc => by
    obtain ⟨hP, hz⟩ := hO.sc _ hc
    obtain ⟨h8, h128, -⟩ := sc_lo hP hz
    have hh := headA_val' hP hz
    exact hq.omega _ (hS.sub _ ((hS.all _ hc).2.2 _ (by unfold Aligned; omega) ⟨by omega, by omega⟩))
  intro info nx s1 s2 a1 emi enx es1 eu
  have M2 := io_hmid' (a := a) ar hA hq.tcbs (hq.nodes _ hq.cur) hq.cur hq.curT
    (P.midR (Locks := Locks) (P.ioWr (Locks := Locks)) hroot hcl (fun p r m y hp hm => (hC p r m y hp hm).1) hsc0)
    (fun p r m y hp hm => (hC p r m y hp hm).2) (fun x hx => (P.fin x hx).2) (hd hX.cur)
    (fun h0 => ⟨(bxi_rh P.bxi h0).1, hd (bxi_rh P.bxi h0).2.1⟩) info nx _ s2 a1 emi enx es1 eu
  exact ⟨M2.k, M2.c, M2.cur, M2.yld, M2.rh, M2.td, M2.rs, M2.dt, M2.cd, M2.af, M2.dom, M2.iok.1.sc, M2.iok.1.inq,
    M2.iok.1.ib, M2.iok.1.bs⟩

-- a64: not ported invCM_entOnce

end walk

/-! ## The program premise and the path -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type}

-- a64: not ported inv_hpzCM

-- a64: not ported inv_pathsKCM2

-- a64: not ported inv_pathsKCM2_startAt

end path

end Fl4ProofsA64.P2.PathObl
