/-
P4 (DESIGN.md §9), S4b, AArch64: **`JStage3EntryA ⇒ UnmTblOk`** — an unmapped page-table cap's table is what `MapPre.newTbl`
needs (`AcVsSpec4`), with no premise beyond the [P] platform constant of `lvUniq_of_entry`.

* `pptrFromPte_ppn`: for a 4K-aligned `q` with `addrFromPPtr q < 2^44`, `pptr_from_pte (PageTablePTE (ppn_from_pptr q)) = q`.
* an unmapped `PageTable p0 false …` cap of a slot: `UnmCap … 4096` gives `H p0 = some (.other 12)` (`R2.core.lookup.vh.1`), so
  `heap.align` (`4096 ∣ p0`) and `heapWin` (`PPTR_BASE ≤ p0`, `p0 + 4096 ≤ PPTR_BASE + 2^44`); `UnmTabA.spec` gives the
  empty table; `VsUniqA.out` gives `p0 ∉ S1 ∪ T2`, which with `vsNode_cls` (a reached table object is a `S1` / `T2` table, a pool,
  a window or a Stage-2 root) makes `specPtr p0` unreachable.
-/
import Fl4ProofsA64.P4.AcVsSpec4
import Fl4ProofsA64.P4.AcVsLevel

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64 Fl4AcBase
open Classical

noncomputable section

theorem pptrFromPte_ppn (q : ObjRef) (h1 : (addrFromPPtr q).toNat % 4096 = 0) (h2 : (addrFromPPtr q).toNat < 2 ^ 44) :
    pptrFromPte (.pageTablePTE (ppnFromPptr q)) = q := by
  have hp : paddrFromPpn (ppnFromPptr q) = addrFromPPtr q := by
    apply BitVec.eq_of_toNat_eq
    unfold paddrFromPpn ppnFromPptr
    have hpl : ppnLen = 32 := by simp [ppnLen, ipaSize, config_ARM_PA_SIZE_BITS_40, pageBits]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, hpl, pageBits, ucast]
    omega
  unfold pptrFromPte pteBaseAddr
  rw [if_pos (show (PTE.pageTablePTE (ppnFromPptr q)).isPageTablePTE = true from rfl)]
  show ptrFromPAddr (paddrFromPpn (ppnFromPptr q)) = q
  rw [hp]
  simp [ptrFromPAddr, addrFromPPtr]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
  {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem unmTbl_of_entry {ar : machine.Arch A} {nA : U64}
    (X : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (hI : fl4A64Platform.s2IpaBits = 40) {sl : CslotPtr} {p : ObjRef} (hh : HolderOkA σ sl.1)
    (hc : capsOfState σ sl = some (.archObjectCap (.pageTableCap p .normalPtT none))) : UnmTblOk σ p := by
  obtain ⟨b, hb, hw, he⟩ := slotCapRel X.toJStage3A hh hc
  have hOS : b ∈ OS := X.toJStage3A.j5.2.1 b hb
  generalize hcA : capAtA (L.mem s) b = c at he
  cases c with
  | PageTable p0 m0 asid0 va0 =>
    cases m0 with
    | true => simp [CapEqA, absCapA, mapDataA] at he
    | false =>
      have hp : specPtr p0 = p := by simp [CapEqA, absCapA, mapDataA] at he; exact he
      subst hp
      have hcap : capA st s b = .PageTable p0 false asid0 va0 := hcA
      obtain ⟨-, ⟨pt0, hk, hty, hall⟩, -⟩ := X.unmPt.pt b hOS p0 asid0 va0 hcap
      have hsl : IsSlotA Z.th b := by
        by_contra hn
        have := X.toJStage3A.j5.2.2 b hOS hn
        rw [hcap] at this; cases this
      have hout := X.j.1.vsu.out b hsl p0 asid0 va0 hcA
      obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, R7⟩ := X.toJStage3A.j7
      obtain ⟨_, _, _, _, _, _, _, _, R2, -, -⟩ := R7
      obtain ⟨z, hz, hH⟩ := R2.core.lookup.vh.1 b hOS p0 4096 (Or.inl ⟨rfl, asid0, va0, hcap⟩)
      have hz12 : z = 12 := Nat.pow_right_injective (le_refl 2) (hz.symm.trans (by norm_num))
      subst hz12
      have hal := X.toJStage3A.sys.ent.heap.align p0 _ hH
      have hwin := X.toJStage3A.heapWin p0 _ hH
      have hbits : (HKind.other 12).bits = 12 := rfl
      rw [hbits] at hal hwin
      have hbase : layout.PPTR_BASE.val = 18446603336221196288 := by rw [pptrBase_litA]; rfl
      have hfb : fl4PptrBaseA.toNat = 18446603336221196288 := rfl
      have hadr : (addrFromPPtr (specPtr p0)).toNat = p0.val - 18446603336221196288 := by
        rw [addrFromPPtr_specPtr, BitVec.toNat_sub, hfb]
        have : p0.bv.toNat = p0.val := rfl
        rw [this]; omega
      refine ⟨pptrFromPte_ppn _ (by rw [hadr]; omega) (by rw [hadr]; omega), ⟨pt0, hk, ptApply_invalid_pteIn pt0 hall⟩, ?_⟩
      intro q sh hr heq
      have gm : s2Geom.topMask = 1023 := by unfold s2Geom; rw [hI]; rfl
      obtain ⟨ko, hko, hcl⟩ := vsNode_cls X.j.1.vs X.j.1.ext (vsReach_node X.j.1.vs X.j.1.ext gm hr)
      rw [heq, hk] at hko
      have hko' : ko = .archObj (.pageTable pt0) := (Option.some.inj hko).symm
      subst hko'
      rcases hcl with ⟨e, -⟩ | ⟨-, hx⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · simp [objCls] at e
      · rcases hx with ⟨t, ht, hq, -⟩ | ⟨t, ht, hq, -⟩
        · exact hout.1 ((specPtr_inj (hq.symm.trans heq)) ▸ ht)
        · exact hout.2 ((specPtr_inj (hq.symm.trans heq)) ▸ ht)
      · simp [objCls] at e
      · simp [objCls] at e
  | Frame p0 sz r dev m0 ept asid0 va0 => cases ept <;> simp [CapEqA, absCapA, absFrameE] at he
  | _ => simp [CapEqA, absCapA] at he

end

end

end Fl4ProofsA64.P4
