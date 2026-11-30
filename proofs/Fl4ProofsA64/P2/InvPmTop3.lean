-- GENERATED from Fl4Proofs/P2/InvPmTop3.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line pte, generation 13): the PageMap slot at the start fact `PmPreG` — `pdw` gone

Gen 12's `serializable_fl4_localW11PRIPmU` had `B : PmObl3` with [J] `pdw` (the plan survives a user write). It is
false at `PmPreF` states whose PML4 cap is orphaned (P2/InvPmPdw.lean) and proved at `PmPreG = PmPreF ∧ PmEx ∧ PmRoot`
(`pm_pdwG`). Here the slot is rebuilt at `PmPreG`:

* `pm_hufG` (`uf` at `PmPreG`: gen 11's `pm_huf` route with `pm_pdwG`, `pmEx_wr`, `pmRoot_wr`);
* **Finding**: gen 12's `PmBlkUW` quantifies the slot's `cap` and the `length` freely (as stpost's `InvBlkW`, which
  stpost gen 13 found false for that reason); for a `cap` the slot does not hold it is false (a `Large` frame cap
  maps through a PD entry the plan did not lock). Replaced by `PmBlkUW2` (`InvBlkW2`'s shape: the cap the accepted
  run reads from the slot and the length's computation as hypotheses), and `pm_accU_of_blkG` goes through stpost's
  `inv_acc_gen2`; `dec`, `ra`, `ro`, `isProgOn` by restriction;
* `PmObl4` = [W] `blk`, [W] `mv`, [W] `roA` (all at `PmPreG`), [P] `cs`, [P] `lk`; `pmPathsG`, `StartPmG`
  (the start fact with `PmEx`, from the plan by `pmEx_of_plan`, and `PmRoot`, not implied by the plan: runs with an
  orphaned PML4 cap are left out), `pm_hSFQG`, **`serializable_fl4_localW11PRIPmG`**.

Premises of `serializable_fl4_localW11PRIPmG` beyond `serializable_fl4_localW11PR`'s (`B : PmObl4`): [W] `blk`
(`PmBlkUW2`),
[W] `mv`, [W] `roA`, [P] `cs`, [P] `lk`. (Not named `…Pm3`: it still has [W] fields.)

No existing statement or file changed.

AArch64 copy (P2-A64I gen 7, `xtask/scripts/port_p2_a64.py`): `PmBlkUW2` and `pm_accU_of_blkG` only, over
the rule-8-tagged `IoRSR (ptU K)` (`FinOK` of the block, the slot words, `inv_acc_genR`) and `IoWr` at `PmWSU`
(`IoPre.ioWrPm`); `pm_hufG` (P3 `SlJAt` facts) and `PmObl4` / `pmPathsG` (chain state) are left out.
-/
import Fl4ProofsA64.P2.InvPmS2A  -- a64: x86_64 P2.InvPmPdw
import Fl4ProofsA64.P2.InvAccGenR  -- a64: x86_64 P2.InvBlk
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP
open Fl4ProofsA64.P2.E2E (Once ReadOnce StartAt SP)
open Fl4Proofs.P2.Serial (Cfg Init ArmInv NoLoc RunAll)

noncomputable section

section huf
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}

-- a64: not ported pm_hufG

end huf

section obl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

variable (st) in
/-- [W] **The decode block of an accepted PageMap run on the guarded store, with the slot's cap and the length's
computation as hypotheses** (`InvBlkW2`'s shape at the user-word sets and `ptU K`). Gen 12's `PmBlkUW` quantified
`cap` and `length` freely, as stpost's `InvBlkW` did; it is false for a `cap` the slot does not hold (a `Large` frame
cap maps through an unlocked PD entry), so the block is asked only for the cap the accepted run reads. -/
def PmBlkUW2 (ar : machine.Arch A) (p : localinv.Plan) (K : KLayoutP) (Locks : S → U64 → Prop)
    (P : S → Prop) : Prop :=
  ∀ s (a : A) info nx s1 s2 a1 buf length cap, P s → msg.msg_info st s (L.curW s) = ok info →
    InvChk st ar s a (L.curW s) p nx s1 s2 a1 →
    (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length)
      else ok info.length) = ok length →
    obj.Slot.cap st p.slot s2 = ok cap →
    ∀ y, syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y →
      syscall.decode_invocation (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) ar s2 a1
          info.label length p.slot cap true true true false buf p.extra = ok y ∧
      ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
        invRep (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
        z.2.2 = core.result.Result.Ok () ∧
        FinOK (L := L) (guard st (PmRSU st K Locks s) (PmWSU st K Locks s))
          (IoRSR st K.ptU Locks s) (PmWSU st K Locks s) ar s z.1 z.2.1

/-- **`acc` from the decode block at `PmPreG`** (gen 12's `pm_accU_of_blk` via stpost's `inv_acc_gen2`). -/
theorem pm_accU_of_blkG (hA : P0.ArchTotal ar) (hK : RegionOKP K) {number : I64}
    (hblk : PmBlkUW2 st ar p K Locks (PmPreG st Cs Ω Sg Ac Locks p K μ)) :
    PmAccUW st ar number p K Locks (PmPreG st Cs Ω Sg Ac Locks p K μ) := fun s a _ _ hE h => by
  obtain ⟨⟨hJ, hq, hG⟩, -, -⟩ := id hE
  have P := hq.1.1.1.ptU hG
  obtain ⟨-, -, -, -, -, -, hsl, -, hlk, -⟩ := pm_core hq
  have hf := P.lay.slotf _ hsl  -- a64: `VmLayA` splits x86_64 `slot8`
  have h0 : p.slot ≠ 0#u64 := fun e => hJ.slots0 (e ▸ hsl)
  -- a64: rule 8: the tagged read set `IoRSR (ptU K)` (x86_64 `IoRS (ptU K)`, `pm_slotRS`, `inv_acc_gen2`)
  have r0 : IoRSR st K.ptU Locks s p.slot := by
    have := P.lockSlotR (p := p.slot) hsl (hlk h0) (o := 0#u64) (by simp) (by simp)
    rwa [wadd_zero hf] at this
  have r8 := P.lockSlotR (p := p.slot) hsl (hlk h0) (o := 8#u64) (by simp) (by simp)
  haveI : GRd (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) st (IoRSR st K.ptU Locks s) :=
    grd_sub (fun _ hy => pmRSU_ioRSR hK hE.2.2.2.2.1 hG hy)  -- a64 (gen 12): [J] `VcKsA` from `PmPreG`
  exact inv_acc_genR (W := PmWSU st K Locks s) hA P
    (hq.1.1.1.ioWrPm hK hG) (pm_seenR hJ hq P) ⟨r0, r8⟩
    (fun info nx s1 s2 a1 buf length cap emi hc hl hk =>
      hblk s a info nx s1 s2 a1 buf length cap hE emi hc hl hk) h

end obl

section slot
variable {S : Type} (st : machine.Store S) [L : LawfulStore st]
variable {A : Type} (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st)

-- a64: not ported PmObl4

variable {st ar}

-- a64: not ported pmPathsG


end slot

section top
variable {S : Type} (st : machine.Store S) [L : LawfulStore st] [Fl4ProofsA64.P1.PlainStore st]
variable {A : Type} (ar : machine.Arch A)
variable (hA : P0.ArchTotal ar) (hm : E2E.MasksWr st) (hSt : P0.StoreTotal st) (a0 : A)

end top

end
end Fl4ProofsA64.P2.E2EP
