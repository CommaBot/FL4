/-
# P2 (AArch64, line P2-A64I gen 7): the tagged set inclusions of the PageMap block and its decode-state facts

AArch64 only (hand-written). x86_64's PageMap block (`P2/InvPmU.lean`, `P2/InvPmBlkC.lean`) reads and writes through the
whole `IoRS (ptU K)` / `IoWS (ptU K)`, which are `PmRSU` / `PmWSU` words there (`pmRSU_ioRS`, `pmWSU_ioWS`: rule 7
only, void at `K.vcpus = ∅`). AArch64's rule 8 gives another bound thread's registers to its VCPU's lock, so here the
block reads the region-tagged `IoRSR (ptU K)` (`P2/InvDelPteIoR.lean`, gen 6) and writes only words that are no
`Special` words:

* `pmWS_of_ptUS`, **`pmRSU_ioRSR`** (`IoRSR (ptU K) ⊆ PmRSU` at a `GateEp` state), `pmRS_vsW` (a walk word off the PTE
  set is a `PmRS` word: gate-owned, no `Special` word);
* `IoPre.st_ns` (an unbound caller's `STATE` is no `Special` word), **`IoPre.ioWrPm`** (`IoWr` at `PmWSU`: the node,
  the unbound caller's registers, its SC's ring and `CONSUMED` are no `Special` words);
* **`pm_s2A`**: at a `PmPreG` entry, after the prefix and the checks (`InvChk`, decode state `s2`), the slot's Frame cap,
  `extra[0]`'s `Pml4` cap, `check_vspace` accepting at `s2`, the walk at `s2` reaching the plan's leaf `e` at the
  caller's `X2` (shift `PAGE_BITS`), and `e` a held PTE word in `PmRS` / `PmWS` (x86_64 `pm_s2`, over `pm_leafA` /
  `pm_decWalkA`).

No named premise. No existing statement changes.

Gen 11: `pmRS_vsWV` (a walk word in no VCPU is a `PmRS` word, no `K.vcpus = ∅`), `IoPre.st_nsN`,
`IoPre.ioWrPmN` (at `NsK`); `pmRS_vsW` / `IoPre.ioWrPm` are their instances.
-/
import Fl4ProofsA64.P2.InvPmRunA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.E2EP
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P2 Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P2.OwnMapV
  Fl4ProofsA64.P2.OwnMapP

noncomputable section

section sets
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
variable {K : KLayoutP} {Locks : S → U64 → Prop} {s : S} {x : U64}

/-- An `IoWS (ptU K)` word that is no `Special` word is a `PmWS` word. -/
theorem pmWS_of_ptUS (hK : RegionOKP K) (hx : IoWS (st := st) K.ptU Locks s x) (hns : ¬ Special K.toKLayoutV x) :
    PmWS st K Locks s x :=
  ⟨hx.1, wpermP_of_V hK (OwnMapV.wpermV_of_own hns hx.2)⟩

/-- **`IoRSR (ptU K) ⊆ PmRSU`** at a `GateEp` state. -/
theorem pmRSU_ioRSR (h : GateEp st K s) (hx : IoRSR st K.ptU Locks s x) : PmRSU st K Locks s x :=
  pmRS_U (pmRS_of_ptUR h hx)

/-- (gen 11) **A walk word off the PTE set and in no VCPU is a `PmRS` word** (no `K.vcpus = ∅`). -/
theorem pmRS_vsWV (hw : VsW K.toKLayout x) (hp : x ∉ K.ptes) (hv : ¬ ∃ v, InVcpu K.toKLayoutV v x) :
    PmRS st K Locks s x := by
  refine pmRS_of_ptUS ⟨hw.1, ?_, Or.inr (own_none (K := K.ptU) hw.2.1)⟩ ?_
  · rintro (hu | hu)
    · exact hw.2.2 hu
    · exact hp hu
  · rintro (h | ⟨t, ht, -⟩)
    · exact hv h
    · rw [hw.2.1] at ht; cases ht

/-- A walk word off the PTE set is a `PmRS` word (gate-owned, no `Special` word). -/
theorem pmRS_vsW (h : GateEp st K s) (hw : VsW K.toKLayout x) (hp : x ∉ K.ptes) : PmRS st K Locks s x :=
  pmRS_vsWV hw hp fun ⟨_, hv⟩ => not_inVcpu_empty h.nv hv

/-- An unbound caller's `STATE` is no `Special` word at a layout without VCPUs. -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.st_ns {K : KLayoutV}
    (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (nv : K.vcpus = ∅)
    (hub : CurUnbound K.vcpuOf (L.curW s)) : ¬ Special K (stA (L.curW s)) := by
  refine notSpecial_of nv fun t ht => ?_
  rw [show stA (L.curW s) = OwnMap.fld (L.curW s) layout.tcb.STATE from rfl,
    P.lay.tcbw _ (P.hT _ P.cT) layout.tcb.STATE (by rw [st_val]; omega) (by rw [st_val]; omega)] at ht
  injection ht with ht
  subst ht
  exact hub

/-- (gen 11) An unbound caller's `STATE` is no `Special` word at `NsK` (no `K.vcpus = ∅`). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.st_nsN {K : KLayoutV}
    (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) (hN : NsK K)
    (hub : CurUnbound K.vcpuOf (L.curW s)) : ¬ Special K (stA (L.curW s)) := by
  have hR : OwnMap.region K.toKLayout (stA (L.curW s)) = .tcb (L.curW s) := by
    rw [show stA (L.curW s) = OwnMap.fld (L.curW s) layout.tcb.STATE from rfl]
    exact P.lay.tcbw _ (P.hT _ P.cT) layout.tcb.STATE (by rw [st_val]; omega) (by rw [st_val]; omega)
  refine hN _ (by rw [hR]; simp) fun t ht => ?_
  rw [hR] at ht
  injection ht with ht
  subst ht
  exact hub

/-- (gen 11) **`IoWr` at `PmWSU` at `NsK`** (`IoPre.ioWrPm` without `K.vcpus = ∅`: `NsK` from `nsK_of hK.base`). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.ioWrPmN (hK : RegionOKP K) (h : GateEp st K s) (hN : NsK K.toKLayoutV)
    (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) : IoWr st (PmWSU st K Locks s) Z s := by
  have Q := P.ptU h
  have hsc : ∀ b, InSC (L.cscW s) (Z (L.cscW s)) b → ¬ Special K.toKLayoutV b := fun b hb => by
    have hr := P.lay.scw _ _ (P.hSc _ P.cscS) b hb
    exact hN _ (by rw [hr]; simp) fun t ht => by rw [hr] at ht; cases ht
  obtain ⟨hP, hz⟩ := P.bxi.2.2.1.1.sc _ P.cscS
  obtain ⟨h8, h128, -⟩ := sc_lo hP hz
  have hv := sc_word_val hP hz (o := layout.sc.CONSUMED) (by simp [layout.sc.CONSUMED])
  have hcv : layout.sc.CONSUMED.val = 8 := by simp [layout.sc.CONSUMED]
  refine ⟨fun o h1 h2 => pmWS_U (pmWS_of_ptUS hK (Q.nd (Locks := Locks) o h1 h2).2 (P.node_nsN hN h1)),
    fun r hr => pmWS_U (pmWS_of_ptUS hK (Q.reg (Locks := Locks) hr).2 (P.reg_nsN hN h.ub hr)),
    fun b ha hb => pmWS_U (pmWS_of_ptUS hK (Q.cscacc.wr b ha hb) (hsc b hb.inSC)),
    pmWS_U (pmWS_of_ptUS hK Q.cscacc.cons (hsc _ ⟨by rw [hv]; omega, by rw [hv, hcv]; omega⟩))⟩

/-- **`IoWr` at `PmWSU`** (module docstring). -/
theorem _root_.Fl4ProofsA64.P2.PathObl.IoPre.ioWrPm (hK : RegionOKP K) (h : GateEp st K s)
    (P : IoPre st K.toKLayout T Cs Ω H Sg Rp Scs Nt Z Ac s) : IoWr st (PmWSU st K Locks s) Z s :=
  P.ioWrPmN hK h (nsK_of_nv h.nv)

end sets

section s2
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop} {p : localinv.Plan} {K : KLayoutP} {μ : U64 → U64}
variable {A : Type} {ar : machine.Arch A}

/-- **The PageMap decode's facts at the decode state** (module docstring). -/
theorem pm_s2A (hA : P0.ArchTotal ar) {s : S} {a : A} {nx : U64} {s1 s2 : S} {a1 : A}
    (hE : PmPreG st Cs Ω Sg Ac Locks p K μ s) (C : InvChk st ar s a (L.curW s) p nx s1 s2 a1) :
    ∃ (fp rt asid va : U64) (mp : Bool) (x0 root rasid e : U64),
      obj.Slot.cap st p.slot s = ok (.Frame fp .Small rt false mp false asid va) ∧
      obj.Slot.cap st p.slot s2 = ok (.Frame fp .Small rt false mp false asid va) ∧
      vspace.extra p.extra 0#usize = ok (some x0) ∧ x0 ∈ K.slots ∧
      obj.Slot.cap st x0 s2 = ok (.Pml4 root true rasid) ∧
      vspace.check_vspace st s2 (.Pml4 root true rasid) 1#u64 = ok (.Ok (root, rasid)) ∧
      vspace.lookup_pt_slot st s2 root (L.mem s2 (regA (L.curW s) layout.reg.X2)) =
        ok { slot := e, shift := vspace.PAGE_BITS } ∧
      e ∈ K.ptes ∧ Locks s e ∧ PmRS st K Locks s e ∧ PmWS st K Locks s e ∧
      vspace.find_vspace_for_asid st s rasid = ok (.Ok root) ∧
      p.slot ∈ K.slots ∧ Locks s p.slot ∧ OutsideObjs st K.heap.tcbs Cs s p.slot := by
  obtain ⟨x0, root, rasid, e, hx0, hx00, hxK, hcx, hf, -, hl, hpt, -, hle, hRS, hWS⟩ := pm_leafA hE
  have W := pm_walkS2 hA hE C
  obtain ⟨⟨hJ, hq, -⟩, -, -⟩ := hE
  have Pb := hq.1.1.1
  obtain ⟨-, es1, eu, -, -, -, -⟩ := C
  have w0 := prefix_writes ar hA Pb.tp Pb.np Pb.cT es1 eu
  have hL : Slot8 K.toKLayout := fun q hq => ⟨Pb.lay.slot8 q hq, Pb.lay.slotf q hq⟩
  have ag : ∀ b, SlotW K.toKLayout b → Aligned b → L.mem s2 b = L.mem s b := fun b hs hb => by
    obtain ⟨q, hq, hbq⟩ := hs
    exact Pb.slot_keep w0 hq hbq hb
  obtain ⟨fp, rt, asid, va, mp, hcs, hsl, -, hlkS, -⟩ := pm_core hq
  have hO : OutsideObjs st K.heap.tcbs Cs s p.slot := by
    obtain ⟨x, hx, hxs⟩ := hq.2
    obtain ⟨Cw, hroot, hcl, hC⟩ := Pb.walk
    obtain ⟨q0, r0, m0, y0, hq0, hm0, hs0⟩ := lookup_slot_cn hroot hcl hx
    rw [← hxs, hs0]; exact (hC q0 r0 m0 y0 hq0 hm0).2.1
  have tk : ∀ k : U64, k.val < 4096 → k.val % 8 = 0 → k.val ≠ 528 →
      L.mem s2 (core.num.U64.wrapping_add (L.curW s) k) = L.mem s (core.num.U64.wrapping_add (L.curW s) k) :=
    fun k h1 h2 h3 => w0.2.2 _ (field_aligned Pb.tA h1 h2) (preW_tcb Pb.tA Pb.np Pb.cT h1 h3)
  have rX2 : L.mem s2 (regA (L.curW s) layout.reg.X2) = L.mem s (regA (L.curW s) layout.reg.X2) := by
    have e := reg_keepK (st := st) Pb.tA (r := layout.reg.X2) (by simp [layout.reg.X2]) (by simp [layout.reg.X2]) tk
    rw [reg_ok, reg_ok] at e; exact ok_inj_ff e
  refine ⟨fp, rt, asid, va, mp, x0, root, rasid, e, hcs, by rw [cap_agree hL hsl ag]; exact hcs, ?_, hxK,
    by rw [cap_agree hL hxK ag]; exact hcx, ?_, ?_, hpt, hle, hRS, hWS, hf, hsl,
    hlkS (fun e => hJ.slots0 (e ▸ hsl)), hO⟩
  · unfold vspace.extra obj.Slot.is_null
    simp only [show ¬ (0#usize ≥ 3#usize) by decide, ↓reduceIte, hx0, bind_ok, decide_eq_true_eq, hx00]
  · rw [check_vspace_trA (m2 := st) (x2 := s) (W.1 rasid)]
    unfold vspace.check_vspace
    simp [hf]
  · rw [rX2, W.2 rasid root _ hf]
    exact hl

end s2

end
end Fl4ProofsA64.P2.E2EP
