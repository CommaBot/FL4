/-
P1 (aarch64, A64-P1 Wave-18 slot 3): **`IrqN` through a CNode `Move` / `Mutate`** and the four-label decode (prefix `cnmi_`).

* **`cpMvI`**: `move_cap` keeps `IrqN` (the destination is no IRQ-node slot; the source becomes `Null`; other slots keep their cap).
* **`cnode.decode_copy.irqN4`**: S1aCnV's `decode_copy.irqN` at the four labels Copy / Mint / Move / Mutate.

Named premises: none beyond S1aCnV's (the destination is no IRQ-node slot). New file only.
-/
import Fl4ProofsA64.P1.S1aCnV

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Ac D : Set U64}

/-- **A `move_cap` step keeps `IrqN`.** -/
theorem cpMvI {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (hm : MdbST st OS s) (hIO : IrqOK OS D (L.ksb s)) (hN : IrqN st (L.ksb s) s) {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) (hnd : ¬ IslN (L.ksb s) dest) :
    CpMv st OS s lbl len buf dest (IrqN st (L.ksb s)) := by
  intro s2 v nc k2 _ hv hs0 hd0 he hn0
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hw2 := cnode.copied_cap.mv (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblT hl4 hwf he) hwf
  rw [he, WP.spec_ok] at hw2
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨pp, nn⟩ := (hm.mdbS.keep k2).lnk hO hv
  refine WP.spec_mono (cdt.move_cap.lrF hO (LR.self s2) hv hd hsd (hO.canon hW hd) (hw2 nc true rfl).2.2 pp nn) ?_
  rintro s' ⟨-, -, -, es, ek⟩ i hi c hc
  have hyd : irqSlotA (L.ksb s) i ≠ dest := fun e => hnd ⟨i, hi, e.symm⟩
  rw [capA_eq] at hc
  have hc' := okinj hc
  by_cases hys : irqSlotA (L.ksb s) i = v
  · rw [hys, es] at hc'; exact Or.inr hc'.symm
  · rw [← hc', ek _ (hIO.1 i hi) hys hyd, k2.capA (hIO.1 i hi)]
    exact hN i hi _ (capA_eq s _)

/-- **A decode of Copy / Mint / Move / Mutate keeps `IrqN`** (S1aCnV's `decode_copy.irqN` at four labels). -/
theorem cnode.decode_copy.irqN4 {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s)
    (hm : MdbST st OS s) (hIO : IrqOK OS D (L.ksb s)) (hN : IrqN st (L.ksb s) s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {lbl len buf dest : U64}
    (hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate) (hd : dest ∈ OS) (hnd : ¬ IslN (L.ksb s) dest) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r => IrqN st (L.ksb s) r.2 ⦄ :=
  cnode.decode_copy.genR hO q hN
    (fun sl hsl hs0 i d => lookup_src_in hT _ (RootOK.of_slot hT (hx sl hsl hs0) (capA_eq s sl)) i d)
    ((cpMvI hO hW hm hIO hN hl4 hd hnd).toR _)
    (fun s2 v nc r k2 w hv hs0 hd0 he hn0 => cpInsI hO hW hm hIO hN
      (cnode.copied_cap.lblF hl4 (CapRt.decodeF_encWf _ _) he) hd hnd s2 v nc k2 w hv hs0 hd0 he hn0)

end Fl4ProofsA64.P1.W7.R.ST
