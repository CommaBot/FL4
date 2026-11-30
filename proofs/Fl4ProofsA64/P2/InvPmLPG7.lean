/-
# P2 (AArch64, line P2-A64I gen 7): `blk` of the PageMap local path at the user-word sets

AArch64 only (hand-written). Ruling 03:19Z: `pm_localPathG5` / `G6`'s [W] `hacc : PmAccW` is false on AArch64 as on
x86_64 (after `plan_with` passes, `decode_page_map` can still fail: `AlignmentError`, `f.asid != asid`,
`f.vaddr != vaddr`, `vaddr + 4095 > USER_TOP`, and `reply_error` reads / writes the caller's IPC-buffer word
`DEBUG_MESSAGE_START + 1`), so the path is x86_64's user-word route (`pm_localPathU`, `P2/InvPmU.lean`) at the start
fact `PmPreG` (`P2/InvPmPdw.lean`):

* **`pm_blkG`**: x86_64 pte gen 15's `blk` (`PmBlkUW2`) at `PmPreG`, from `pmAccG` and `pmFinG` (`P2/InvPmBlkD.lean`,
  `P2/InvPmBlkE.lean`) at the store guarded to `PmRSU s` / `PmWSU s`: the tagged reads `IoRSR (ptU K) ⊆ PmRSU`
  (`pmRSU_ioRSR`), `IoWr` at `PmWSU` (`IoPre.ioWrPm`), a non-`Special` `IoWS (ptU K)` word is a `PmWS` word
  (`pmWS_of_ptUS`), user words and the leaf's `PmRS` / `PmWS` are `PmRSU` / `PmWSU` words by definition; [J] `hbuf`
  (`InvBufJ8`: the caller's 128 buffer words are aligned user words; x86_64: P3 `invBufJ8_of`);
* (gen 8) the gen-7 top `pm_localPathG7` is pruned: the PageMap path is `pm_localPathA` (`P2/InvPmLPG8.lean`, no [W]).

Named premises of `pm_blkG`: `hA`; [J] `hK : RegionOKP K`; [J] `hbuf` (`InvBufJ8`). Gen 12: `PmPreG`'s [J] `VcKsA`
feeds `pmRSU_ioRSR`, the caller's `STATE` is no `Special` word at `nsK_of hK.base` (no `K.vcpus = ∅`; statement
unchanged).
-/
import Fl4ProofsA64.P2.InvPmBlkE
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **`blk` at `PmPreG`** (x86_64 gen 13's [W] `PmBlkUW2`, proved; module docstring). Premises: `hA`, [J] `hK`,
[J] `hbuf`. -/
theorem pm_blkG (hA : P0.ArchTotal ar) (hK : RegionOKP K)
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K μ s → InvBufJ8 st K.toKLayout s) :
    PmBlkUW2 st ar p K Locks (PmPreG st Cs Ω Sg Ac Locks p K μ) := by
  intro s a info nx s1 s2 a1 buf length cap hE emi C _ hcap y hy
  have hG := hE.1.2.2
  have hks := hE.2.2.2.2.1
  have Pb := hE.1.2.1.1.1.1
  have P := Pb.ptU hG
  have hW : IoWr st (PmWSU st K Locks s) K.heap.scBits s := Pb.ioWrPm hK hG
  obtain ⟨hdec, hrep⟩ := pmAccG (R := PmRSU st K Locks s) (W := PmWSU st K Locks s)
    (gS := guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) hA hK hE (fun _ h => pmRSU_ioRSR hK hks hG h)
    (fun b hb => ⟨hb.1, Or.inl hb.2⟩) (fun b hb => ⟨hb.1, Or.inr hb⟩) hW
    (fun _ h hns => pmWS_U (pmWS_of_ptUS hK h hns)) (fun b hb => ⟨hb.1, Or.inl hb.2⟩)
    (fun b hb => ⟨hb.1, Or.inr hb⟩) (hbuf s hE) emi C hcap hy
  refine ⟨hdec, fun z hz => ⟨hrep z hz, ?_⟩⟩
  have hsw : SWr (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) st (L.curW s) sched.TS_RUNNING :=
    SWr.of_W (pmWS_U (pmWS_of_ptUS hK (P.stw (Locks := Locks)).2 (Pb.st_nsN (nsK_of hK.base) hG.ub)))
  haveI : GRd (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) st (IoRSR st K.ptU Locks s) :=
    grd_sub (fun _ hy => pmRSU_ioRSR hK hks hG hy)
  exact pmFinG hA hE hW hsw (hbuf s hE) emi C hcap hy hz

end

end Fl4ProofsA64.P2.E2EP
