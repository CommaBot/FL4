/-
P3 (aarch64, A64-P3 S3 gen 25, ruling 22:14Z Q3): **the post-unmap cap write as a `JAtZAX → JAtZAX` step** — FL4's
`set_cap` of the unmapped cap into the invoked slot (`vspace.rs` `decode_frame` / `decode_page_table` after the
unmap: `Frame … false false 0 0`, `PageTable ptr false 0 0`) against l4v's `setCap`, with `JAtZAX` before and after
and no `JEntA` / `SysInvA` at the written state: the slot-word step needs only A64 P1's slot-set facts (`OSOK`, the
relation's slots in `OS`), the outside-the-slots footprint off the slot words and aligned, and the call-site MDB tree.
The x86 counterpart is the cap write of `P3/VsFrameMapRel` / `EptCore.frameUnmapF`'s tail.

* **`JAtZAX.of_setcapA`**: from `JAtZAX` at `(s, σ)`, the slot facts and the cap-tree facts (the tree at `OS`, the
  null non-relation slots, the old cap non-null, the new one non-null, `UA`-alike to it, encodable, `CapRelA`-related to
  the spec cap and `CapObjOkA`): `set_cap` succeeds, `setCap` has the matching outcome (a `SpecSlotA` step), FL4 writes
  only cap words (`WritesIn … CapW`), and `JAtZAX` and the tree hold after. The same steps as gen 22's
  `restart_setcapJA` after its restart, with `JAtZAX` and those facts in place of `JEntA`.
* `footNOff_ksA` / `footNAl_ksA`: the slot facts carried across steps that keep `ksb` / `cpu` (`P3/VsTabJA`'s
  `FootNA.of_ksA`, gen 25: the outside-the-slots footprint reads the state only through them).

No named premise; no decode-site hypothesis. No existing statement changed.
-/
import Fl4ProofsA64.P3.VsTabJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

set_option maxHeartbeats 2000000 in
/-- **`JAtZAX` across an in-place cap write**, the relation under `P` (the cap source may need `P`) (module docstring). -/
theorem JAtZAX.of_setcapCondA (J : JAtZAX (L := L) AR Z s a σ m) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW T {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c : capability.Cap} {sc : Fl4SpecA64.Cap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcn : c ≠ .Null) (hc0 : capA st s (cslotAddrA cte) ≠ .Null) (hua : UA c (capA st s (cslotAddrA cte)))
    (hok : CapObjOkA Z c) {P : Prop} (hptc : P → PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ).1 ∧ SpecSlotA σ σ2 ∧
      WritesIn st s s2 (W7.CapW T {b | InOS OS b} ∅) ∧
      (P → JAtZAX (L := L) AR Z s2 a σ2 m) ∧ TreeA st OS Z.G.chains Z.G.par s2 ∧ StateRelA Z.th (L.mem s2) σ2 := by
  have hP1 := J.1.place
  have hcs : IsSlotA Z.th (cslotAddrA cte) := hab.isSlot hP1
  have hos := hsub _ hcs
  obtain ⟨w0, w1, hen, hd⟩ := CapRt.decode_encode _ hEnc
  have a0x := hO.al0 hos
  have a8x := hO.al hos (k := 8#u64) (by simp) (by simp)
  obtain ⟨v8, -, -⟩ := vals hO hos
  have hw2 : WritesIn st s (L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1)
      (W7.CapW T {b | InOS OS b} ∅) := by
    have := W7.obj.Slot.set_cap.capw (st := st) (s := s) (c := c) (osw hO hos)
    rw [set_cap_eq hen, WP.spec_ok] at this
    exact this
  generalize hs2 : L.wr (L.wr s (cslotAddrA cte) w0) (wa (cslotAddrA cte) 8#u64) w1 = s2 at hw2
  have hcx : capAtA (L.mem s2) (cslotAddrA cte) = c := by
    have hd' := hd
    unfold capAtA
    rw [← hs2, L.mem_wr_ne a8x a0x (by omega), L.mem_wr_same a0x, L.mem_wr_same a8x]
    rw [CapRt.decode_eq] at hd'
    exact okinj hd'
  have hcapo : ∀ y, IsSlotA Z.th y → y ≠ cslotAddrA cte → capAtA (L.mem s2) y = capAtA (L.mem s) y := by
    intro y hy hne
    rw [capAtA_eq, capAtA_eq, ← hs2]
    exact capA_wr2_other hO hos (hsub y hy) hne
  obtain ⟨o, hσ2, hSR, HS⟩ := StateRelA.setAbsA J.1.st hP1 hab (by rw [hcx]; exact hca) hcapo
  have hT2 : TreeA st OS Z.G.chains Z.G.par s2 := by
    rw [← hs2]; exact hT.set_cap hO hos hd hcn hc0 hua
  have C1 := J.1.cdt
  have hC : CdtRelA st Z.th s2 (setObjA σ cte.1 o) Z.G :=
    CdtRelA.mkA (cdtTree_of hT2 hsub fun y hy hn => by
        rw [← hs2, capA_wr2_other hO hos hy (fun e => hn (e ▸ hcs))]; exact hnul y hy hn)
      C1.cdt C1.cdt_slot
      (fun sl hsl => by rw [← hs2, revA_wr2A hO hos (hsub _ (hsl.isSlot hP1))]; exact C1.orig sl hsl)
      C1.par_slot C1.po
  refine ⟨s2, _, by rw [← hs2]; exact set_cap_eq hen, hσ2, HS, hw2,
    fun hP => J.of_slotWrites hw2 (fun b hb hf => hoff b hf hb) hal Z.G HS hSR hC (fun y hy => ?_)
      (PtClosedA.of_set (hptc hP) hcx hcapo hrt hpt), hT2, hSR⟩
  by_cases hne : y = cslotAddrA cte
  · subst hne; rw [hcx]; exact hok
  · rw [hcapo y hy hne]; exact J.capObj hy

set_option maxHeartbeats 2000000 in
/-- **`JAtZAX` across an in-place cap write** (module docstring). -/
theorem JAtZAX.of_setcapA (J : JAtZAX (L := L) AR Z s a σ m) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hoff : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW T {b | InOS OS b} ∅ b)
    (hal : ∀ b, FootNA (L := L) Z s b → Aligned b)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c : capability.Cap} {sc : Fl4SpecA64.Cap}
    (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hcn : c ≠ .Null) (hc0 : capA st s (cslotAddrA cte) ≠ .Null) (hua : UA c (capA st s (cslotAddrA cte)))
    (hok : CapObjOkA Z c) (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) c)
    (hrt : RootSetA (capAtA (L.mem s) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s) (cslotAddrA cte) c := by pt_nr) :
    ∃ s2 σ2, obj.Slot.set_cap st (cslotAddrA cte) s c = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ).1 ∧ SpecSlotA σ σ2 ∧
      WritesIn st s s2 (W7.CapW T {b | InOS OS b} ∅) ∧
      JAtZAX (L := L) AR Z s2 a σ2 m ∧ TreeA st OS Z.G.chains Z.G.par s2 := by
  obtain ⟨s2, σ2, h1, h2, h3, h4, h5, h6, -⟩ :=
    J.of_setcapCondA hO hsub hoff hal cte hab hEnc hca hT hnul hcn hc0 hua hok (P := True) (fun _ => hptc) hrt hpt
  exact ⟨s2, σ2, h1, h2, h3, h4, h5 trivial, h6⟩

/-- The slot facts carried to a state with the same `ksb` / `cpu`. -/
theorem footNOff_ksA {T OS : Set U64} {s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (h : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW T {b | InOS OS b} ∅ b) :
    ∀ b, FootNA (L := L) Z s' b → ¬ W7.CapW T {b | InOS OS b} ∅ b :=
  fun b hb => h b (FootNA.of_ksA hks.symm hcpu.symm hb)

theorem footNAl_ksA {s' : S} (hks : L.ksb s' = L.ksb s) (hcpu : L.cpu s' = L.cpu s)
    (h : ∀ b, FootNA (L := L) Z s b → Aligned b) : ∀ b, FootNA (L := L) Z s' b → Aligned b :=
  fun b hb => h b (FootNA.of_ksA hks.symm hcpu.symm hb)

end

end

end Fl4ProofsA64.P3
