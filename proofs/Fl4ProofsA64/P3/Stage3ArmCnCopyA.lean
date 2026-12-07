/-
P3 (AArch64, merge line, D8 step 5 (iii)): **the CNode Copy / Mint arm** — the caller's Restart, then `cdt::insert`
of the derived cap (cnode.rs `decode_copy`'s `insert_with_cap` with the source's cap), against l4v `cap_insert`,
keeps `JStage3A`.

* `JStage3A.capInsertA` (Lift 1b): the arm after its Restart, with no Restart (the IRQ Handler Set arm, `Stage3LiftIrqSetA`,
  inserts at the state after the deletion); `JStage3A.cnodeCopyA` is the Restart then `capInsertA`.
* `JStage3A.cnodeCopyA`: one `of_capDerivA` application: the refinement `cap_insert_refinesA` (its `hub` / `hsib`
  from `JEntA`, as `cap_insert_dA`), J5 from `J5A.insA` at the ghost of the refinement (`sbp_eqA`), the slot caps
  from `CapsFromA.of_insA`, the spec side from `capInsert_outA`. Final-state `SysL` and J7 are hypotheses
  (Option A/X); the case hypotheses are the decode's facts about the derived cap and the two CNode slots.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmCnMoveA
import Fl4ProofsA64.P3.Stage3BodyKeepA
import Fl4ProofsA64.P3.Stage3CnInsA
import Fl4ProofsA64.P3.IpcXferLoopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- `HandlersActiveA` along `insert_with_cap`: the new cap's handler is the source's or of an active IRQ (Lift 1b;
`HandlersActiveA.ins_derived` with `hd` weakened). -/
theorem HandlersActiveA.insGenA {G : List (List U64)} {s s' : S} (h : HandlersActiveA st G s)
    {src dest : U64} (hsrc : src ∈ G.flatten)
    (hk : ∀ y ∈ G.flatten, ∀ i, capA st s' y = .IrqHandler i → capA st s y = .IrqHandler i)
    (hd : ∀ i, capA st s' dest = .IrqHandler i → capA st s src = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hks : L.ksb s' = L.ksb s)
    (hst : ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    HandlersActiveA st (insG src dest G) s' := fun y hy i k => by
  rcases (mem_insG_flat hsrc).1 hy with rfl | hy0
  · rcases hd i k with hs | ⟨h1, h2⟩
    · have ⟨h1, h2⟩ := h src hsrc i hs
      exact ⟨h1, by rw [hks, hst i h1]; exact h2⟩
    · exact ⟨h1, by rw [hks, hst i h1]; exact h2⟩
  · have ⟨h1, h2⟩ := h y hy0 i (hk y hy0 i k)
    exact ⟨h1, by rw [hks, hst i h1]; exact h2⟩

/-- **`J5A.insA` with `hirq` weakened** (Lift 1b): the inserted cap `nc` is an `IrqHandler i` only when the source holds
one or no handler of `i` exists (a fresh issue) and the IRQ is active at `s`. -/
theorem J5A.insGenA {Z : XSetsA} {H : Heap} {s : S} {σ σ' : Fl4SpecA64.State Unit} {m m' : Fl4SpecA64.McState}
    (hO : OSOK H.tcbs H.omega H.frame OS) (J : J5A st Z H OS s σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s) {src dest : U64} (hsrc : src ∈ OS) (hd : dest ∈ OS)
    (hSs : IsSlotA Z.th src) (hSd : IsSlotA Z.th dest)
    (hsn : capA st s src ≠ .Null) (hdn : capA st s dest = .Null) (hdc : obj.sext48 dest = ok dest)
    {nc : capability.Cap} (hw : CapRt.EncWf nc)
    (hsh : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s src))
    (hbd : badgeA nc = badgeA (capA st s src) ∨ badgeA (capA st s src) = 0#u64)
    (hirqB : ∀ i, capA st s src = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s src = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s src = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hut : isUtA (capA st s src) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y src)
    (hzb : isZbA (capA st s src) = false)
    (hst : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) :
    cdt.insert_with_cap st s nc (capA st s src) src dest ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' dest = nc ∧
      FullA (capA st s' src) (capA st s src) ∧ (∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y) ∧
      J5A st { Z with G := ⟨insG src dest Z.G.chains, insParA Z.G.par src dest
        (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s src) (capA st s src) nc (revFA nc (capA st s src)))⟩ } H OS s' σ' m' ⦄ := by
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hsG : src ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsrc, hsn⟩
  have hdG : dest ∉ Z.G.chains.flatten := fun h => ((hT.lk.members _).1 h).2 hdn
  have hsd : src ≠ dest := fun e => hdG (e ▸ hsG)
  have hnN : NxA st s src ≠ 0#u64 → NxA st s src ∈ OS := fun h => inOS _ (F.nxm _ hsG h)
  refine WP.spec_mono (WP.spec_and (WP.spec_and
    (cdt.insert_with_cap.lrF (osokA hO) (LR.self s) hsrc hd hsd hdc rfl hsn hw hnN)
    (cdt.insert_with_cap.srcF hO hsrc hd hsd rfl hw hnN))
    (insWC_bitsA hO hsrc hd hsd rfl hw hnN)) ?_
  rintro s' ⟨⟨⟨w, hL, ed, -, -, ek, -⟩, hfull⟩, hbk, hrd, hfd⟩
  have hc1 : Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s' src) = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s src) ∧
      badgeA (capA st s' src) = badgeA (capA st s src) := by
    rcases hfull with e | ⟨p, b, i, d, i1, h1, h2, -⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
  have aOS : ∀ a, (a = dest ∨ a ∈ Z.G.chains.flatten) → a ∈ OS := fun a ha => ha.elim (fun e => e ▸ hd) (inOS a)
  have C : InsCtxA st OS Z.G.chains Z.G.par s s' src dest nc (capA st s' src) := by
    refine ⟨hT.lk, hT.tree, J.1.1, hsG, hdG, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      hsh, hbd, hc1.1, hc1.2, hut, hzb⟩
    · have e := (hL a (aOS a ha)).2
      rw [e]
      by_cases e1 : a = dest <;> by_cases e2 : a = src <;> simp [e1, e2, hsd, Ne.symm hsd]
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact ed
      · rw [if_neg e1]
        by_cases e2 : a = src
        · rw [if_pos e2, e2]
        · rw [if_neg e2]; exact ek a (aOS a ha) e2 e1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hrd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).1
    · by_cases e1 : a = dest
      · rw [if_pos e1, e1]; exact hfd
      · rw [if_neg e1]; exact (hbk a (aOS a ha) e1).2
  have hk : ∀ y ∈ Z.G.chains.flatten, ∀ i, capA st s' y = .IrqHandler i ↔ capA st s y = .IrqHandler i :=
    fun y hy i => by
      by_cases e2 : y = src
      · rw [e2]
        rcases hfull with e | ⟨p, b, ii, d, i1, h1, h2, -⟩
        · rw [e]
        · rw [h1, h2]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      · rw [ek y (inOS y hy) e2 (C.dne hy)]
  refine ⟨w, ed, hfull, ek, ⟨C.inv, ?_, ?_⟩, J.2.1, fun y hy hns => ?_⟩
  · exact Fl4ProofsA64.P1.W7.R.ST.IrqRunA.ins J.1.2.1 hT.lk.nodup hsG hdG hk
      (fun i h => hirqN i (ed.symm.trans h)) (fun i h => ed.trans (hirqB i h))
  · exact HandlersActiveA.insGenA J.1.2.2 hsG (fun y hy i h => (hk y hy i).1 h)
      (fun i h => hirqA i (ed.symm.trans h)) w.1 (hst s' w)
  · have f1 : y ≠ src := fun e => hns (e ▸ hSs)
    have f2 : y ≠ dest := fun e => hns (e ▸ hSd)
    rw [ek y hy f1 f2]; exact J.2.2 y hy hns

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a `cap_insert` of `nc` from `ss` into `sd`, without the Restart, the derivation facts as
hypotheses** (module docstring): `hno` / `hoffN` (the new cap's object and node facts), `hub` / `hsib` / `hbeq` (the
parent bit of the spec's `cap_insert`), `hJ5` (J5 across `insert_with_cap`). `SysL` / `SymL` at the final state and J7
are hypotheses. -/
theorem JStage3A.capInsertGenA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss)))
    (hal : UA nc (capA st s (cslotAddrA ss)) ∨ Fl4ProofsA64.P1.W7.R.ST.SubA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hsci : NoIdleCapV m n anc) (hno : CapObjOkA Z nc) (hoffN : NodeOffA (L.ksb s) nc)
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hbeq : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) =
      isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
        (revFA nc (capA st s (cslotAddrA ss))))
    (hJ5 : (∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
        ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i)) →
      ∀ σ' : Fl4SpecA64.State Unit, cdt.insert_with_cap st s nc (capA st s (cslotAddrA ss)) (cslotAddrA ss)
        (cslotAddrA sd) ⦃ s' =>
        WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ capA st s' (cslotAddrA sd) = nc ∧
        FullA (capA st s' (cslotAddrA ss)) (capA st s (cslotAddrA ss)) ∧
        (∀ y ∈ OS, y ≠ cslotAddrA ss → y ≠ cslotAddrA sd → capA st s' y = capA st s y) ∧
        J5A st { Z with G := ⟨insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains, insParA Z.G.par (cslotAddrA ss)
          (cslotAddrA sd) (isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
            (revFA nc (capA st s (cslotAddrA ss))))⟩ } H OS s' σ' m ⦄)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  have J1 := J
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := J1.j5.2.1 _ hsS
  have xd : cslotAddrA sd ∈ OS := J1.j5.2.1 _ hdS
  have cd0 : capA st s (cslotAddrA sd) = .Null := hdn
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null := J1.j5.2.2
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  have hokAnc : CapOkA σ.interruptIrqNode sd anc := by
    have h0 := capOk_insA E1.j.1.irq hdo hoffN
    cases nc with
    | PageTable p mp asid va =>
      cases mp
      · rw [← hanc]; exact h0
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hanc
        refine ⟨fun irq hirq' hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
        have hi := h0.1 irq hirq' hsl
        simp [IrqCapA, absCapA] at hi
    | _ => rw [← hanc]; exact h0
  have hIns : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) =
      cdt.insert_with_cap st s nc (capA st s (cslotAddrA ss)) (cslotAddrA ss) (cslotAddrA sd) := by
    unfold cdt.insert; rw [capA_eq, bind_ok]
  have hst0 : ∀ s', WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) →
      ∀ i : U64, i.val < 5376 → L.mem s' (irqStAddrA (L.ksb s) i) = L.mem s (irqStAddrA (L.ksb s) i) :=
    fun s' w i hi => w.mem_eq (hfal _ (.irq i hi)) (hoff _ (.irq i hi))
  have mJ := hJ5 hst0 σ
  rw [← hIns] at mJ
  have hsd0 : cslotAddrA ss ≠ cslotAddrA sd := fun e => hsn (by rw [e]; exact hdn)
  have hsG0 : cslotAddrA ss ∈ Z.G.chains.flatten := (hTr.lk.members _).2 ⟨xs, hsn⟩
  have mB : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      (∀ y ∈ OS, y ≠ cslotAddrA sd → Fl4ProofsA64.P1.W7.R.ST.revA st s' y = Fl4ProofsA64.P1.W7.R.ST.revA st s y ∧
        fbA st s' y = fbA st s y) ∧
      Fl4ProofsA64.P1.W7.R.ST.revA st s' (cslotAddrA sd) = revFA nc (capA st s (cslotAddrA ss)) ∧
      fbA st s' (cslotAddrA sd) = revFA nc (capA st s (cslotAddrA ss)) ⦄ := by
    rw [hIns]
    exact insWC_bitsA hO xs xd hsd0 rfl hw (fun h => ((hTr.lk.members _).1 ((hTr.lk.lkF hO.nz).nxm _ hsG0 h)).1)
  have mv := WP.spec_and (WP.spec_and (cap_insert_refinesA s σ Z.G J1.j.1.st J1.j.1.cdt hP hO hTr J1.j5.2.1 hnul hAs hAd
    hsn cd0 hdc hwf hanc hw hn hal hk hut hub hsib) mJ) mB
  obtain ⟨s2, hs2, ⟨⟨σ2, hm, hst2, hcdt2, -, HS, hcs2⟩, w, ed, hfull, ek, -⟩, hbk, hrb, -⟩ := spec_existsA mv
  have j5' : J5A st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m := by
    have mJ2 := hJ5 hst0 σ2
    rw [← hIns] at mJ2
    obtain ⟨s2', hs2', -, -, -, -, J5'⟩ := spec_existsA mJ2
    rw [hs2] at hs2'; have e := okinj hs2'; subst e
    rw [hbeq]; exact J5'
  have jx : JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s2 a σ2 m := by
    refine J1.j.of_slotWrites w (fun b hb' hb => hoff b hb hb') hfal _ HS hst2 hcdt2 (fun y hy => ?_)
      (PtClosedA.ofTab (PtCapClosedA.of_ins (PtSrcA.of_deriv hsS hD) hcs2)
        (TabClosedA.of_copy hcs2
          (RootCopyA.of_der (mem := L.mem s) hsS (by rw [capAtA_eq (st := st)]; exact hrd))))
    rcases hcs2 y hy with e | e | ⟨p, b, i, d, e⟩ <;> rw [e]
    · exact J1.j.capObj hy
    · exact hno
    · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), trivial⟩
  have F : CapsFromA st OS s s2 :=
    CapsFromA.of_insA xs xd hD cd0 ed hfull (fun p b i d h => hTr.ut.fib _ xs p b i d h) ek
      (fun y hy hyd => (hbk y hy hyd).1)
      (fun fr => by rw [hrb]; exact revFA_frame (by rw [ed] at fr; exact fr) _)
  -- the spec side
  obtain ⟨asc, hgs, -⟩ := getCap_eqA J1.j.1.st hAs
  obtain ⟨dc, hgd0, -⟩ := getCap_eqA J1.j.1.st hAd
  have hgd : ∀ y ∈ (getCap (Z := Unit) sd σ).1, y.2 = σ := fun y hy => by
    rw [hgd0] at hy; obtain rfl : y = (dc, σ) := hy; rfl
  obtain ⟨σa, σb, v, h1, h2, ecdt, eorig, ekh⟩ := capInsert_outA hgs hgd hm
  obtain ⟨c2, o2, -⟩ := setCap_keepsA h2
  have A1 : σa.cdt = σ.cdt ∧ σa.isOriginalCap = σ.isOriginalCap ∧ WfKeepA σ σa ∧
      ∀ p o', σa.kheap p = some o' → ∃ o, σ.kheap p = some o ∧
        (∀ b c, Fl4SpecA64.capOf o' b = some c → ((p, b) = ss ∧ c = maxFreeIndexUpdate asc) ∨
          Fl4SpecA64.capOf o b = some c) ∧
        ∀ n, (∃ cs, o' = .cnode n cs ∧ wellFormedCnodeN n cs) ↔ (∃ cs, o = .cnode n cs ∧ wellFormedCnodeN n cs) := by
    rcases h1 with rfl | h1
    · exact ⟨rfl, rfl, WfKeepA.of_kheap rfl, fun p o h => ⟨o, h, fun _ _ h => Or.inr h, fun _ => Iff.rfl⟩⟩
    · obtain ⟨c1, o1, -⟩ := setCap_keepsA h1
      exact ⟨c1, o1, setCap_wfA _ _ _ _ h1, setCap_objsA h1⟩
  have W : WfKeepA σ σ2 := (A1.2.2.1.trans (setCap_wfA _ _ _ _ h2)).trans (WfKeepA.of_kheap ekh)
  have hms : σ2.machineState = σ.machineState := capInsert_msA _ _ _ _ _ hm
  have ec : σ2.cdt = Function.update σ.cdt sd (if v then some ss else σ.cdt ss) := by
    rw [ecdt, c2, A1.1]
  have eo : σ2.isOriginalCap = Function.update σ.isOriginalCap sd
      (decide (Fl4SpecA64.isCapRevocable anc asc)) := by
    rw [eorig, o2, A1.2.1]
  have kk : ∀ r : Fl4SpecA64.CslotPtr, (r = ss ∨ r = sd) → σ.kheap r.1 ≠ none := by
    intro r hr
    rcases hr with e | e <;> rw [e]
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      rw [hCs.1, hk1]; simp
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pd _ hCd.2
      rw [hCd.1, hk1]; simp
  have hcdtS : ∀ x y, σ2.cdt x = some y → ∀ sl, sl = x ∨ sl = y →
      σ.kheap sl.1 ≠ none ∨ ∃ x0 y0, σ.cdt x0 = some y0 ∧ (sl = x0 ∨ sl = y0) := by
    intro p q h sl hsl
    rw [ec] at h
    by_cases ep : p = sd
    · rw [ep, Function.update_self] at h
      rcases hsl with e | e
      · exact Or.inl (kk _ (Or.inr (e.trans ep)))
      · split at h
        · cases h; exact Or.inl (kk _ (Or.inl e))
        · exact Or.inr ⟨ss, q, h, Or.inr e⟩
    · rw [Function.update_of_ne ep] at h
      exact Or.inr ⟨p, q, h, hsl⟩
  have horig : ∀ p, σ2.isOriginalCap p = true → σ.kheap p.1 ≠ none ∨ σ.isOriginalCap p = true := fun p h => by
    by_cases ep : p = sd
    · exact Or.inl (kk _ (Or.inr ep))
    · rw [eo, Function.update_of_ne ep] at h; exact Or.inr h
  have origLive : ∀ sl, σ2.isOriginalCap sl = true → AbsSlotA Z.th sl := fun p h => by
    by_cases ep : p = sd
    · rw [ep]; exact hAd
    · rw [eo, Function.update_of_ne ep] at h; exact J1.origLive p h
  have capE : ∀ sl c, specCapAtA σ2 sl = some c →
      specCapAtA σ sl = some c ∨ (sl = sd ∧ c = anc) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc) := by
    refine specCapAtA_orA (Q := fun sl c => (sl = sd ∧ c = anc) ∨ (sl = ss ∧ c = maxFreeIndexUpdate asc)) HS
      (fun p o h => ?_)
    rw [ekh] at h
    obtain ⟨ob, kb, cb, wb⟩ := setCap_objsA h2 p o h
    obtain ⟨oa, ka, ca, wa'⟩ := A1.2.2.2 p ob kb
    refine ⟨oa, ka, fun b c hb => ?_, fun n => (wb n).trans (wa' n)⟩
    rcases cb b c hb with h | h
    · exact Or.inl (Or.inl h)
    · rcases ca b c h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hsAsc : specCapAtA σ ss = some asc := by
    obtain ⟨cs, hk1, hwf1, hr1⟩ := J1.j.1.st.cnode ps _ hCs.2
    obtain ⟨c0, hc0, -⟩ := hr1 ss.2 rfl
    have hk2 : σ.kheap ss.1 = some (.cnode ss.2.length cs) := by rw [hCs.1]; exact hk1
    have hm0 : (c0, σ) ∈ (getCap (Z := Unit) ss σ).1 := getCap_cnode_memA hk2 hwf1 hc0
    rw [hgs] at hm0
    have e0 : c0 = asc := (Prod.mk.inj hm0).1
    unfold specCapAtA; simp only [hk2]; rw [if_pos hwf1, ← e0]; exact hc0
  have hsc : ∀ sl c, specCapAtA σ2 sl = some c → (∃ sl0, specCapAtA σ sl0 = some c) ∨ NoIdleCapV m n c :=
    fun sl c h => by
      rcases capE sl c h with h | ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inl ⟨sl, h⟩
      · exact Or.inr (e ▸ hsci)
      · rw [e]
        cases asc
        all_goals first
          | exact Or.inl ⟨ss, hsAsc⟩
          | exact Or.inr ⟨fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  have nullOrig : ∀ sl, specCapAtA σ2 sl = some .nullCap → σ2.isOriginalCap sl = false := fun sl h => by
    by_cases f1 : sl = sd
    · exfalso
      rw [f1] at h
      exact specCap_nnA jx.1.st hAd
        (fun h' => hn ((show capAtA (L.mem s2) (cslotAddrA sd) = nc from ed).symm.trans h')) h
    by_cases f2 : sl = ss
    · exfalso
      rw [f2] at h
      refine specCap_nnA jx.1.st hAs (fun h' => ?_) h
      have h'' : capA st s2 (cslotAddrA ss) = .Null := h'
      rcases hfull with e | ⟨p, b, i, d, i1, -, e, -⟩
      · exact hsn (e.symm.trans h'')
      · rw [e] at h''; cases h''
    rw [eo, Function.update_of_ne f1]
    rcases capE sl _ h with h0 | ⟨e, -⟩ | ⟨e, -⟩
    · exact J1.nullOrig sl h0
    · exact absurd e f1
    · exact absurd e f2
  -- the buffer slots, the tables
  have wA : WritesIn st s s2 (fun b => Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) := writesIn_alAG w
  have hB : ∀ b, (Aligned b ∧ W7.CapW H.tcbs {b | InOS OS b} ∅ b) → W7.CapW H.tcbs H.omega H.frame b :=
    fun b hb => os_capw hO hb.1 hb.2
  obtain ⟨-, -, -, -, -, fld, -, -⟩ := W7.blk_of_capw (BXI.blk J1.sys.ent.bxi) wA hB
  have sbS : ∀ t ∈ Z.T, sbWordA t ∈ OS := fun t ht =>
    J1.j5.2.1 _ ⟨t, Or.inr ⟨(J1.j.1.thT t).2 ht, 2, by simp [tcbSlotsA], (bufSlot_eqA t).symm⟩⟩
  have sbK : ∀ t ∈ Z.T, capA st s2 (sbWordA t) = capA st s (sbWordA t) := fun t ht =>
    ek _ (sbS t ht) (cnSlot_ne_sbA hP hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_sbA hP hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have ib : ∀ t ∈ Z.T, L.mem s2 (ibWordA t) = L.mem s (ibWordA t) :=
    fun t ht => fld t (by rw [J1.tcbs]; exact ht) 3512#u64 (by simp) (by simp) (by simp)
  have bufCover : BufCover st Z.T Bf s2 σ2 := BufCover.mapA J1.bufCover J1.bufNative J1.j.1.st jx.1.st
    (fun t ht => (J1.j.1.thT t).2 ht) HS ib (fun t ht => by rw [sbK t ht]; exact .refl _)
  have bufNative : BufNativeA Z.T (L.mem s2) := BufNativeA.mapA J1.bufNative (fun t ht q sz' rr dv m' e' a' v' h => by
    rw [sbK t ht] at h
    have hb := J1.bufNative t ht
    rw [bufSlot_eqA, capAtA_eq (st := st), h] at hb
    exact hb)
  have vk : ∀ Pt Ub : Set U64, VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt →
      VsKeep st (L.ksb s) Pt s s2 := fun Pt Ub vr =>
    VsKeep.of_w vr.al w (fun b hb => J1.vsr_offCapWA vr hb)
  have unmPt : UnmPtSpecA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } m OS s2 σ2 := by
    obtain ⟨Pt, Ub, vr, -, -, -, -, -, -, link, -, -⟩ := J1.j7
    exact UnmPtSpecA.derivA F HS w.1 w.2.1 (vk Pt Ub vr) link
      (fun p h => ⟨fun i hi hf => h.mem i hi (FootA.monoA
        (Z := { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))), S1 := ∅ }) rfl rfl
        (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
        (fun _ h => h) (FootA.of_ksA w.1.symm w.2.1.symm hf)), h.obj⟩) J1.unmPt
  have bufOff : BufOffA st { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
      (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } OS s2 Bf :=
    ⟨J1.bufOff.os, fun b hb => by rw [w.1]; exact J1.bufOff.vs b hb,
      fun b hb q hq => J1.bufOff.page b hb q (SchedPageA.derivBackA F rfl rfl rfl rfl rfl hq), J1.bufOff.vcw,
      fun bp hbp => (J1.bufOff.pin bp hbp).keepC rfl rfl fun t ht _ => sbK t ht⟩
  have sinv : SInvXA σ2 m n := J1.sinv.capInsert hokAnc hm
  refine ⟨s2, σ2, hs2, hm, Sched.BodyKeepA.ofSlot HS hms,
    fun p y k h => HS.keep h (fun r cs e => by cases e) (fun x e => by cases e), ?_⟩
  have hfh : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_fhA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_fhA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_fhA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have htmo : ∀ t ∈ Z.T, capA st s2 (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) =
      capA st s (slotIdx t layout.tcb.SLOT_TIMEOUT_HANDLER) := fun t ht =>
    ek _ (J1.j5.2.1 _ (isSlot_tmoA ((J1.j.1.thT t).2 ht)))
      (cnSlot_ne_tmoA J1.j.1.place hCs.1 hCs.2 ((J1.j.1.thT t).2 ht))
      (cnSlot_ne_tmoA J1.j.1.place hCd.1 hCd.2 ((J1.j.1.thT t).2 ht))
  have hvt : IdleSlotNewA σ σ2 m n := IdleSlotNewA.of_cnodeA J1.sidle fun sl c h => by
    rcases capE sl c h with h | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl h
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode pd _ hCd.2
      exact Or.inr ⟨_, cs, by rw [e, hCd.1]; exact hk1⟩
    · obtain ⟨cs, hk1, -⟩ := J1.j.1.st.cnode ps _ hCs.2
      exact Or.inr ⟨_, cs, by rw [e, hCs.1]; exact hk1⟩
  exact J1.of_capDerivA (hsub := J1.j5.2.1) (hnul := J1.j5.2.2) (hfh := hfh) (htmo := htmo) (hvt := hvt)
    (symL := symL s2 hs2) w F HS W hms hoff hfal hcdtS horig origLive nullOrig hsc (sysl s2 hs2) jx sinv bufCover
    bufNative unmPt bufOff j5' (j7 s2 σ2 hs2 hm)


set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across a `cap_insert` of a cap derived from the source's, without the Restart** (module docstring): the
body of `cnodeCopyA` after its Restart, `capInsertGenA` with the derivation facts from the shapes. -/
theorem JStage3A.capInsertA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirqB : ∀ i, capA st s (cslotAddrA ss) = .IrqHandler i → nc = .IrqHandler i)
    (hirqN : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      ∀ y ∈ Z.G.chains.flatten, capA st s y ≠ .IrqHandler i)
    (hirqA : ∀ i, nc = .IrqHandler i → capA st s (cslotAddrA ss) = .IrqHandler i ∨
      (i.val < 5376 ∧ L.mem s (irqStAddrA (L.ksb s) i) ≠ 0#u64))
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    (symL : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } H OS s2 σ2 m) :
    ∃ s2 σ2, cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧ Sched.BodyKeepA σ σ2 ∧
      (∀ p y k, σ.kheap p = some (.schedContext y k) → σ2.kheap p = some (.schedContext y k)) ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  have J1 := J
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := J1.j5.2.1 _ hsS
  have xd : cslotAddrA sd ∈ OS := J1.j5.2.1 _ hdS
  have cd0 : capA st s (cslotAddrA sd) = .Null := hdn
  have E1 := J1.toJEntA
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J1.j.1.cdt.tree.grow J1.j5.2.1 (fun x hx hn => J1.j5.2.2 x hx hn)
  have hoff := footN_offA E1
  have hfal := FootNA.aligned J1.j.1 (bxi_nodes E1.sys.ent.bxi) E1.scAl E1.ap.vcAl
  obtain ⟨_, -, hcr⟩ := J1.j.1.st.getAbsA hAs
  have hov : NoOvA (capA st s (cslotAddrA ss)) := noOvA_of_wf hcr.1
  have hsr := srA_shape hsh hov hcr.1 hsn hz
  have hd := derivA_of _ _ hsr hbd
  have hno : CapObjOkA Z nc := (J1.j.capObj hsS).of_shapeA hsh hcv
  have hoffN : NodeOffA (L.ksb s) nc := (NodeOffA.of_ctOff (E1.sys.sysl.ct _ xs)).of_shapeA hsh
  have hzb : isZbA (capA st s (cslotAddrA ss)) = false := by
    generalize capA st s (cslotAddrA ss) = c at hz
    cases c <;> first | rfl | exact absurd rfl (hz _ _ _)
  have hss : sraA (capA st s (cslotAddrA ss)) nc = true := by
    have h1 := J1.j5.1.1.self _ ((hTr.lk.members _).2 ⟨xs, hsn⟩) hzb
    unfold srMA at h1
    rw [sraA_congr rfl hsh1]; exact h1
  have hbeq : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) =
      isPFA (Fl4ProofsA64.P1.W7.R.ST.revA st s (cslotAddrA ss)) (capA st s (cslotAddrA ss)) nc
        (revFA nc (capA st s (cslotAddrA ss))) := by
    unfold insBA
    rw [J1.j.1.cdt.orig ss hAs]
    exact sbp_eqA _ _ _ hsh hsr hss hk hwf
  exact JStage3A.capInsertGenA (J := J) ss sd hCs hCd hsn hdn hdc hwf hanc hw hn hD hrd (Or.inl hal) hk hut hdo hsci hno hoffN
    (hub_ofA E1 hAs xs hd) (hsib_ofA J1.j.1.cdt hAs hd) hbeq
    (fun hst σ' => J5A.insGenA (σ' := σ') (m := m) (m' := m) hO J1.j5 hTr xs xd hsS hdS hsn cd0 hdc hw hsh1 hbd1 hirqB
      hirqN hirqA hut hzb hst) symL sysl j7

set_option maxHeartbeats 4000000 in
/-- **`JStage3A` across the CNode Copy / Mint arm** (module docstring). -/
theorem JStage3A.cnodeCopyA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s : S} {a : A}
    {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (ss sd : Fl4SpecA64.CslotPtr) {ps pd : U64}
    (hCs : ss.1 = specPtr ps ∧ Z.th ps = some (.cnode ss.2.length))
    (hCd : sd.1 = specPtr pd ∧ Z.th pd = some (.cnode sd.2.length))
    (hsn : capA st s (cslotAddrA ss) ≠ .Null) (hdn : capA st s (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hD : Fl4ProofsA64.P3.DerivA nc (capA st s (cslotAddrA ss))) (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hsh : Fl4ProofsA64.P3.shapeA nc = Fl4ProofsA64.P3.shapeA (capA st s (cslotAddrA ss)))
    (hsh1 : Fl4ProofsA64.P1.W7.R.ST.shapeA nc = Fl4ProofsA64.P1.W7.R.ST.shapeA (capA st s (cslotAddrA ss)))
    (hbd1 : badgeA nc = badgeA (capA st s (cslotAddrA ss)) ∨ badgeA (capA st s (cslotAddrA ss)) = 0#u64)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hirq : ∀ i, nc = .IrqHandler i ↔ capA st s (cslotAddrA ss) = .IrqHandler i)
    (hz : ∀ p t k, capA st s (cslotAddrA ss) ≠ .Zombie p t k)
    (hut : isUtA (capA st s (cslotAddrA ss)) = true → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc) (hsci : NoIdleCapV m n anc)
    (symL : ∀ s2, cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) =
      ok s2 → SymL st H Z.Cs s2)
    (sysl : ∀ s2, cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) =
      ok s2 → SysL st H Z.Cs OS ia ie s2)
    (j7 : ∀ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) →
      cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 →
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd (stUpdA σ σ.curThread x .restart)).1 →
      J7A st (J7R2A st ar nA) { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA (stUpdA σ σ.curThread x .restart) ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS s2 σ2 m) :
    ∃ x s2 σ2, σ.kheap σ.curThread = some (.tcb x) ∧
      sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok (L.wr s (stA (L.curW s)) sched.TS_RESTART) ∧
      cdt.insert st (L.wr s (stA (L.curW s)) sched.TS_RESTART) nc (cslotAddrA ss) (cslotAddrA sd) = ok s2 ∧
      ((), σ2) ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
        (insBA (stUpdA σ σ.curThread x .restart) ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) }
        H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s2 a σ2 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ2 := by
  have hAs : AbsSlotA Z.th ss := ⟨ps, hCs.1, Or.inl hCs.2⟩
  have hAd : AbsSlotA Z.th sd := ⟨pd, hCd.1, Or.inl hCd.2⟩
  obtain ⟨x, hk0, heq, -, J1, -, hOS1, -⟩ := J.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have hO : OSOK H.tcbs H.omega H.frame OS := J1.sys.ent.os
  have hP := J1.j.1.place
  have hsS := hAs.isSlot hP
  have hdS := hAd.isSlot hP
  have xs : cslotAddrA ss ∈ OS := RS.sub _ hsS
  have xd : cslotAddrA sd ∈ OS := RS.sub _ hdS
  have cs0 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA ss) = capA st s (cslotAddrA ss) :=
    hOS1.capA xs
  have cd0 : capA st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA sd) = .Null := (hOS1.capA xd).trans hdn
  rw [← cs0] at hsn hD hrd hal hk hsh hsh1 hbd1 hbd hirq hz hut hcv j7 ⊢
  generalize hs0 : L.wr s (stA (L.curW s)) sched.TS_RESTART = s0 at heq J1 hOS1 sysl symL j7 cs0 cd0 hsn hD hrd hal hk hsh hsh1 hbd1 hbd hirq hz hut hcv ⊢
  generalize hσ0 : stUpdA σ σ.curThread x .restart = σ0 at J1 j7 ⊢
  have hdo0 : ¬ IrqNodeA (L.ksb s0) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc) := by
    rw [← hs0, L.ksb_wr]; exact hdo
  obtain ⟨s2, σ2, hs2, hm, hbk, -, J3⟩ := JStage3A.capInsertA (J := J1) ss sd hCs hCd hsn cd0 hdc hwf hanc hw hn hD hrd hal hk hsh
    hsh1 hbd1 hbd (fun i h => (hirq i).2 h) (fun i h => Or.inl ((hirq i).1 h)) (fun i h => Or.inl ((hirq i).1 h)) hz hut
    hdo0 hcv hsci symL sysl (fun s2 σ2 h1 h2 => by
      have h3 := j7 x s2 σ2 hk0 h1 (by rw [hσ0]; exact h2)
      rw [hσ0] at h3; exact h3)
  refine ⟨x, s2, σ2, hk0, heq, hs2, by rw [hσ0]; exact hm, ?_⟩
  rw [hσ0]; exact ⟨J3, hbk⟩

end

end

end Fl4ProofsA64.P3
