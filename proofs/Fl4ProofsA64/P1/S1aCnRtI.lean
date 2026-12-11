/-
P1 (aarch64, A64-P1 Wave-18 slot 3): **`IrqN` through CNode `Rotate`** (prefix `cnrt_`).

* **`mvI`** / **`swI`**: one `move_cap` / `swap` step keeps `IrqN` (the written slots are no IRQ-node slots; a moved-from slot becomes `Null`).
* **`cnode.decode_rotate.irqN`**: Rotate's two branches (`swap` when `src = dest`, else the pivot into `dest` then the source into the pivot slot).

Named premises: [S] `hNIp` (the pivot lookup from every extra slot returns no IRQ-node slot; `dest` is S1aCnV's `hNI`). New file only.
-/
import Fl4ProofsA64.P1.S1aCnMvI

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS D : Set U64} {kb : U64}

/-- **A `move_cap` step keeps `IrqN` and `MdbS`** (`dest` is no IRQ-node slot; `src` becomes `Null`, the others keep their cap). -/
theorem mvI {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) (hm : MdbS st OS s)
    (hIO : IrqOK OS D kb) (hN : IrqN st kb s) {src dest : U64} {nc : capability.Cap} (hs : src ∈ OS) (hs0 : capA st s src ≠ .Null)
    (hd : dest ∈ OS) (hd0 : capA st s dest = .Null) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null) (hal : AlikeA nc (capA st s src))
    (hnd : ¬ IslN kb dest) :
    cdt.move_cap st s nc src dest ⦃ s' => (IrqN st kb s' ∧ MdbS st OS s') ∧ capA st s' src = .Null ∧
      ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y ⦄ := by
  have hsd : src ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨pp, nn⟩ := hm.lnk hO hs
  refine WP.spec_mono (WP.spec_and (cdt.move_cap.lrF hO (LR.self s) hs hd hsd (hO.canon hW hd) hw pp nn)
    (cdt.move_cap.mdbS hO hm hs hs0 hd hd0 (hO.canon hW hd) hw hn hal)) ?_
  rintro s' ⟨⟨-, -, -, es, ek⟩, m⟩
  refine ⟨⟨fun i hi c hc => ?_, m⟩, es, ek⟩
  rw [capA_eq] at hc
  have hc' := okinj hc
  by_cases hys : irqSlotA kb i = src
  · rw [hys, es] at hc'; exact Or.inr hc'.symm
  · rw [← hc', ek _ (hIO.1 i hi) hys fun e => hnd ⟨i, hi, e.symm⟩]
    exact hN i hi _ (capA_eq s _)

/-- **A `swap` step keeps `IrqN`** (neither swapped slot is an IRQ-node slot). -/
theorem swI {s : S} (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) (hm : MdbS st OS s)
    (hIO : IrqOK OS D kb) (hN : IrqN st kb s) {x1 x2 : U64} {c1 c2 : capability.Cap} (h1 : x1 ∈ OS) (h2 : x2 ∈ OS)
    (hne : x1 ≠ x2) (hw1 : CapRt.EncWf c1) (hw2 : CapRt.EncWf c2) (hn1 : ¬ IslN kb x1) (hn2 : ¬ IslN kb x2) :
    cdt.swap st s c1 x1 c2 x2 ⦃ s' => IrqN st kb s' ⦄ := by
  obtain ⟨p1, n1⟩ := hm.lnk hO h1
  obtain ⟨p2, n2⟩ := hm.lnk hO h2
  refine WP.spec_mono (cdt.swap.lrWF hO (LR.self s) h1 h2 hne (hO.canon hW h1) (hO.canon hW h2) hw1 hw2 p1 n1 p2 n2) ?_
  rintro s' ⟨-, -, -, -, ek⟩ i hi c hc
  rw [capA_eq] at hc
  rw [← okinj hc, ek _ (hIO.1 i hi) (fun e => hn1 ⟨i, hi, e.symm⟩) fun e => hn2 ⟨i, hi, e.symm⟩]
  exact hN i hi _ (capA_eq s _)

/-- **A decode of Rotate keeps `IrqN`** (module docstring; [S] `hNIp`). -/
theorem cnode.decode_rotate.irqN {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {s : S}
    (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega)
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq) (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s)
    (hm : MdbST st OS s) (hIO : IrqOK OS D (L.ksb s)) (hN : IrqN st (L.ksb s) s)
    {extra : Aeneas.Std.Array obj.Slot 3#usize} (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) {len buf dest : U64}
    (hd : dest ∈ OS) (hnd : ¬ IslN (L.ksb s) dest)
    (hnp : ∀ e0 ∈ extra.val, e0 ≠ 0#u64 → ∀ i d : U64,
      cspace.lookup_pivot_slot st s (capA st s e0) i d ⦃ r => ∀ x, r = .Ok x → ¬ IslN (L.ksb s) x ⦄) :
    cnode.decode_rotate st s len buf extra dest ⦃ r => IrqN st (L.ksb s) r.2 ⦄ := by
  have keepN {s3 : S} (k : OSKeep st OS s s3) : IrqN st (L.ksb s) s3 := fun i hi c hc => by
    rw [capA_eq] at hc
    rw [← okinj hc, k.capA (hIO.1 i hi)]
    exact hN i hi _ (capA_eq s _)
  refine cnode.decode_rotate.genP (P := IrqN st (L.ksb s)) (Pv := fun x => ¬ IslN (L.ksb s) x) hO q hT hN hx
    (fun e0 he hn i d => WP.spec_mono (WP.spec_and (lookup_piv_in hT _ (RootOK.of_slot hT (hx e0 he hn) (capA_eq s e0)) i d)
      (hnp e0 he hn i d)) fun _ ⟨h1, h2⟩ x e => ⟨h1 x e, h2 x e⟩) ?_ ?_
  · intro s3 src pv sd pd ns np k _ hsrc hpv hPv hps hpd hs0 hp0 hsd e1 e2 hns hnp'
    have hwns := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
    have hwnp := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
    rw [e1, WP.spec_ok] at hwns
    rw [e2, WP.spec_ok] at hwnp
    exact swI hO hW (hm.mdbS.keep k) hIO (keepN k) hsrc hpv hps.symm hwns hwnp (by rw [hsd]; exact hnd) hPv
  · intro s3 src pv sd pd ns np k _ hsrc hpv hPv hps hpd hs0 hp0 hsd hd0 e1 e2 hns hnp'
    have has := objects.update_cap_data.al true sd (capA st s src)
    have hwns := objects.update_cap_data.wf true sd (capA st s src) (CapRt.decodeF_encWf _ _)
    have hap := objects.update_cap_data.al true pd (capA st s pv)
    have hwnp := objects.update_cap_data.wf true pd (capA st s pv) (CapRt.decodeF_encWf _ _)
    rw [e1, WP.spec_ok] at has hwns
    rw [e2, WP.spec_ok] at hap hwnp
    refine WP.spec_mono (mvI hO hW (hm.mdbS.keep k) hIO (keepN k) hpv (by rw [k.capA hpv]; exact hp0) hd
      (by rw [k.capA hd]; exact hd0) hwnp hnp' (by rw [k.capA hpv]; exact hap.ne hnp') hnd) ?_
    rintro s4 ⟨⟨hN4, m4⟩, es, ek⟩
    have c4 : capA st s4 src = capA st s src := by rw [ek src hsrc hps.symm hsd, k.capA hsrc]
    exact WP.spec_mono (mvI hO hW m4 hIO hN4 hsrc (by rw [c4]; exact hs0) hpv es hwns hns
      (by rw [c4]; exact has.ne hns) hPv) fun _ h => h.1.1

end Fl4ProofsA64.P1.W7.R.ST
