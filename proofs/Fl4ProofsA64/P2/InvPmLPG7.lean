/-
# P2 (AArch64, line P2-A64I gen 7): the PageMap local path at the user-word sets with `blk` proved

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
* **`pm_localPathG7`**: `pm_localPathU` at `Pre := PmPreG`, `RS / WS / DS = PmRSU / PmWSU / IoDS`, program
  `R.invBodyPmG`, with `hacc := pm_accU_of_blkG … (pm_blkG …)` and gen 6's `pm_dec`, `pm_ra`, `pm_ro`, `pm_isProgOn`
  restricted to `PmPreG` (x86_64 gen 13's `pmPathsG` without the chain state).

Named premises of `pm_localPathG7`: `hA`; [J] `hK : RegionOKP K`, [J] `hU : UserOKP K`; [P] `hm`; [J] `hbuf`;
**[W] `hmv`** (`PmMoveW`), **[W] `hroA`** (`PmRoAccW`: `ReadOnce` of accepting runs); [J] `huf` (a user-word write
keeps `PmPreG`, the locks and the sets); inside `PmPreG`: [P] `CurUnbound` (`GateEp`), [J] `PmVs` (`VsLayA`, no table
at 0), and the start facts `PmEx`, `PmRoot` (x86_64's). No existing statement changes.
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
  have Pb := hE.1.2.1.1.1.1
  have P := Pb.ptU hG
  have hW : IoWr st (PmWSU st K Locks s) K.heap.scBits s := Pb.ioWrPm hK hG
  obtain ⟨hdec, hrep⟩ := pmAccG (R := PmRSU st K Locks s) (W := PmWSU st K Locks s)
    (gS := guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) hA hE (fun _ h => pmRSU_ioRSR hG h)
    (fun b hb => ⟨hb.1, Or.inl hb.2⟩) (fun b hb => ⟨hb.1, Or.inr hb⟩) hW
    (fun _ h hns => pmWS_U (pmWS_of_ptUS hK h hns)) (fun b hb => ⟨hb.1, Or.inl hb.2⟩)
    (fun b hb => ⟨hb.1, Or.inr hb⟩) (hbuf s hE) emi C hcap hy
  refine ⟨hdec, fun z hz => ⟨hrep z hz, ?_⟩⟩
  have hsw : SWr (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) st (L.curW s) sched.TS_RUNNING :=
    SWr.of_W (pmWS_U (pmWS_of_ptUS hK (P.stw (Locks := Locks)).2 (Pb.st_ns hG.nv hG.ub)))
  haveI : GRd (guard st (PmRSU st K Locks s) (PmWSU st K Locks s)) st (IoRSR st K.ptU Locks s) :=
    grd_sub (fun _ hy => pmRSU_ioRSR hG hy)
  exact pmFinG hA hE hW hsw (hbuf s hE) emi C hcap hy hz

/-- **The AArch64 PageMap local path at `PmPreG`, `blk` proved** (module docstring). Premises: `hA`, [J] `hK`, [J] `hU`,
[P] `hm`, [J] `hbuf`, [W] `hmv`, [W] `hroA`, [J] `huf`. -/
noncomputable def pm_localPathG7 (ar : machine.Arch A) (hA : P0.ArchTotal ar) (hK : RegionOKP K) (hU : UserOKP K)
    (number : I64) (p : localinv.Plan) (hm : E2E.MasksWr st)
    (hbuf : ∀ s, PmPreG st Cs Ω Sg Ac Locks p K μ s → InvBufJ8 st K.toKLayout s)
    (hmv : PmMoveW st ar number p K Locks μ (PmPreG st Cs Ω Sg Ac Locks p K μ))
    (hroA : PmRoAccW st ar number p K Locks μ (R.invBodyPmG number p) (PmPreG st Cs Ω Sg Ac Locks p K μ))
    (huf : ∀ s b v, PmPreG st Cs Ω Sg Ac Locks p K μ s → b ∈ K.user → Aligned b →
      PmPreG st Cs Ω Sg Ac Locks p K μ (L.wr s b v) ∧ Locks (L.wr s b v) = Locks s ∧
        PmRSU st K Locks (L.wr s b v) = PmRSU st K Locks s ∧
        PmWSU st K Locks (L.wr s b v) = PmWSU st K Locks s ∧
        IoDS (st := st) (L.wr s b v) = IoDS (st := st) s) :
    E2E.LocalPath (ownP K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout μ) (· ∈ K.user) :=
  pm_localPathU (K := K) (m0 := μ) (Locks := Locks) ar hA hK hU number p hm
    (P := PmPreG st Cs Ω Sg Ac Locks p K μ) (fun _ h => h.1.2.1.1.1.1) (fun _ h => h.1.2.2.ub)
    (pm_accU_of_blkG hA hK (pm_blkG hA hK hbuf)) (fun s a r hE => pm_dec hA hK number s a r hE.1) hmv
    (fun s s' a r0 r hE => pm_ra hA number s s' a r0 r hE.1) huf (R.invBodyPmG number p)
    ((pm_isProgOn hA number).mono (fun _ hy => by
      obtain ⟨s0, hP, Al⟩ := hy
      exact ⟨s0, hP.1, alt_pmU Al⟩))
    (pm_noZero number p) hroA (fun s s' a r hE => pm_ro hA number s s' a r hE.1)

end

end Fl4ProofsA64.P2.E2EP
