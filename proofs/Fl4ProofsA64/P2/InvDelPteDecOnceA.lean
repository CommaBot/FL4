-- GENERATED from Fl4Proofs/P2/InvDelPteOnceP.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line invj, generation 8): the Delete PTE-arm path as a `LocalPath` for `ownP` (`inv_localPathPP`)

The remaining obligations of the PTE-arm path at `Pre := PreP` (P2/InvDelPteAccP.lean), read set `InvRSP`, write
set `InvWSP`, decline set `IoDS`, and the path itself:

* `invU_decOnceP`, `invPlanD_wrP`: scripted copies of `invU_decOnce` / `invPlanD_wrF` at `InvQFP` (`del_coreP`
  for `del_core`);
* **`inv_isProgOnP`** (`IsProgOn` over `InvRSP`'s alternatives, no premise: `inv_isProgOnR` with the pruned body's
  tree `R.invBodyG`, `hSC` from `del_coreP`, `Alt.anti`);
* **`invOblPP`** (`PathObl`: `invAccPP`, `invDecPP`, `invRSP_read_own`, `invWSP_write_own`, `invWSP_aligned`,
  `invMovePP` with `hmA` from `PreP` itself — the TCB `AFFINITY` agreement is `IoQ`'s second half, carried in
  `Pre` and kept by user writes, `ioQ_wr`);
* **`invRaPP`** (`read_aligned`: accepted runs by `invAccPP` + `interp_agree`, declines by `inv_ra_decR`),
  **`invUfPP`** (`user_free`: `PreP` and the sets kept by an aligned user write; [P] `hlk` the locks are kept, as
  `InvPremW.lk`), **`invSidePP`**;
* **`invRoPP`** (`ReadOnce`): declines by `inv_dec_guardRSR` + `once_of_guardG`; accepted runs with `InvLen` by the
  accepted run on `guard st (IoRSP s) (IoWSP s)` (`invAccPL`, from `invBlkPL`: the `length ≥ 2` arm, `len_ge2`),
  then `once_of_guardG` / `onceU_monoR` / `once_agreeJ`; truncated accepted runs by `invU_entOnce` +
  `invU_decOnceP` (`Once` for `InvCMRS s` at the entry), moved to `InvRSP s` along the run on
  `guard st (InvRSP s) (InvWSP s)` by `once_meetG` (P2/OnceMeet.lean), then `once_agreeJ`;
* **`inv_localPathPP`**: the `LocalPath (ownP K) …` at a layout with `RegionOKP`, `UserOKP`, no VCPU.

Premises of `inv_localPathPP`: `hA`, [P] `hm` (`MasksWr`), `hCs` (`Cs` below 64, from a bundle state at the slot),
[P] `hlk` (locks kept by an aligned user write). No [J]/[W]. New module; no existing statement changes.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.

AArch64 copy (P2-A64I gen 10, `xtask/scripts/port_p2_a64.py`): `invU_decOnceP` only, generic in the entry predicate `P`
(`hP`: x86_64's `SlJAt ∧ InvQFP`, with `InvJA` for `SlJAt`) with the buffer facts the [J] premise `hbuf`
(x86_64: P3 `invBufJ8_of`). A line `-- a64: not ported` marks a declaration left out; other deltas are marked
`-- a64:`.
-/
import Fl4ProofsA64.P2.InvDelPteRaR
import Fl4ProofsA64.P2.InvDelPteEnt  -- a64: `InvQFP`, `del_coreP`
import Fl4ProofsA64.P2.OnceMeet
import Fl4ProofsA64.P2.InvURoTrA  -- a64: x86_64 P2.InvURoTr
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField oAFFINITY)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

section restP
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayout} {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}
variable {A : Type} {ar : machine.Arch A}

-- a64: not ported invPlanD_wrP

/-- (invj gen 8) **The decode onward of an accepted truncated PTE-arm Delete reads once** (`invU_decOnce` at `InvQFP`) (`InvUDecOnceW` at
`Pre ∧ ¬ InvLen`; module docstring). No premise. -/
theorem invU_decOnceP (hA : P0.ArchTotal ar) {number : I64} {p : localinv.Plan} {m0 : U64 → U64}
    {P : S → Prop} (hP : ∀ s, P s → InvJA (L := L) K s ∧ InvQFP st Cs Ω Sg Ac Locks p K m0 s)  -- a64: generic `P`
    (hbuf : ∀ s, P s → InvBufJ8 st K s) :  -- a64: [J] (x86_64 P3 `invBufJ8_of`)
    InvUDecOnceW st ar number p K Locks (fun s => P s ∧ ¬ InvLen st s) := by
  intro s a info nx s1 s2 a1 buf length cap r' hE hac emi C ebuf ecap hlen h Wd
  obtain ⟨hPs, hnL⟩ := hE
  obtain ⟨-, hqf⟩ := hP s hPs  -- a64: generic `P`
  obtain ⟨sA, aA, h0⟩ := hac
  have P := hqf.1.1.1
  obtain ⟨cp, cr, cg, cgb, -, -, -, -, -, -, -, hcs, hsl, -⟩ := del_coreP hqf
  have hlbl : info.label = fl4_abi.label.CNodeDelete := (hqf.1.2.2.1 _ info (cur_thread_ok s) emi).1
  have hil : info.length < 2#u64 := by
    by_contra hc
    apply hnL
    intro t info' ht hi'
    have et : t = L.curW s := ok_inj_ff (ht.symm.trans (cur_thread_ok s))
    subst et
    rw [emi] at hi'
    have ei : info = info' := ok_inj_ff hi'
    subst ei
    have : ¬ info.length.val < 2 := fun h' => hc (by scalar_tac)
    omega
  have hlen' := hlen hil
  have enx := C.1
  have es1 := C.2.1
  have eu := C.2.2.1
  have hL : Slot8 K := fun q hq => ⟨P.lay.slot8 q hq, P.lay.slotf q hq⟩
  have w0 := prefix_writes ar hA P.tp P.np P.cT es1 eu
  have ag : ∀ b, SlotW K b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq, hbq⟩ := hs
    exact P.slot_keep w0 hq hbq hb
  have ecap0 := ecap
  rw [cap_agree hL hsl ag, hcs] at ecap0
  have hcap' : cap = .CNode cp cr cg cgb := (ok_inj_ff ecap0).symm
  subst hcap'
  have M := invCM_hmid (Locks := Locks) hA P h0 info nx s1 s2 a1 emi enx es1 eu
  have hctR : IoRS (st := st) K Locks s (L.nodeAt s2 (L.cpu s2) layout.node.CUR_THREAD) := by
    rw [M.c, nodeAt_of_ksb M.k]
    exact (P.nd (Locks := Locks) layout.node.CUR_THREAD (by simp [layout.node.CUR_THREAD])
      (by simp [layout.node.CUR_THREAD])).1
  have edec : ∀ m : machine.Store S, sched.cur_thread m s2 = sched.cur_thread st s2 →
      decCNG m ar s2 a1 fl4_abi.label.CNodeDelete length p.slot (.CNode cp cr cg cgb) true true true false buf
        p.extra = ok (.Err (.Sys .TruncatedMessage), s2, a1) := by
    intro m hm
    unfold decCNG
    rw [hm, cur_thread_ok]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact cnode_decode_trunc ar m hlen'
  unfold invCMRest at h ⊢
  rw [hlbl] at h ⊢
  refine once_gstep (R0 := IoRS (st := st) K Locks s) (W0 := IoWS (st := st) K Locks s)
    (fun q hq => ⟨ioRS_cm hq, hq.2.1⟩) (fun q hq => P.ioWS_nu hq) (R.decCNG_nz _ _ _ _ _ _ _ _ _ _) h
    (fun r h1 => ?_) (fun r h1 hk Wd1 _ => ?_)
  · rw [R.decCNG_eq] at h1 ⊢
    rw [edec _ (sched.cur_thread.guard (gS := PathObl.guard st (IoRS (st := st) K Locks s)
      (IoWS (st := st) K Locks s)) s2 hctR)]
    rw [edec st rfl] at h1
    exact h1
  rw [R.decCNG_eq] at h1
  obtain ⟨r0, er0, rfl⟩ := bind_shape h1
  rw [edec st rfl] at er0
  obtain rfl := ok_inj_ff er0
  dsimp only at hk ⊢
  unfold R.invPostG at hk ⊢
  simp only [SProg.bind_eq_sbind, SProg.pure_eq_ret, SProg.sbind_assoc, SProg.sbind, SProg.blk] at hk ⊢
  exact invU_replyOnce P M (fun x5 Wd' T' er hk' =>
    invU_tailOnce hA P hcs hsl (hbuf s hPs) C ecap hlen' er hk' Wd' T') hk Wd1


end restP

end Fl4ProofsA64.P2.PathObl

-- a64: not ported: the path (`inv_localPathPP` and its obligations; AArch64: `P2/InvDelPteLPA.lean`)
