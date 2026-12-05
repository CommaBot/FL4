/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA`): **`cap_insert_dA` from what it reads of `JEntA`**, so an insert
after steps that write only words off the relation's footprint and off the `OS` slots (the extra-cap transfer's
badge stores into the receive buffer) is refined without re-establishing A64 P1's whole `SysInvA`.

* **`InsBaseA`**: `JAtZAX`, `OSOK`, the `OS` slots canonical (`hCan`, a case hypothesis), the nodes' and SCs' and VCPUs' alignment, the `FootNA` / `CapW`
  disjointness (`footN_offA`), A64 P1's `CtOff` and `UtRev` at the state; **`InsBaseA.of_jEntA`** (from
  `JEntA`), **`InsBaseA.keep`** (to a state with the same kernel-state base and core, the `OS` slots' words kept
  and `JAtZAX` re-established there; `FootNA.of_ksbA` maps the footprint back).
* **`cap_insert_jBA`** / **`cap_insert_dBA`**: `cap_insert_jA` / `cap_insert_dA` (`InsertA`, `InsDisA`) with
  `InsBaseA` for `JEntA`; the bodies are theirs with each `JEntA` projection replaced by the field, and the
  posts also give `SpecSlotA` and the slots' caps (`InsSlotsA`, from A64 P1's `lrF` / `srcF`).

Case hypotheses only; no named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.InsDisA
import Fl4ProofsA64.P3.SlotJA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A footprint word at a state with the same kernel-state base and core is one at the first. -/
theorem FootNA.of_ksbA {Z : XSetsA} {s s1 : S} (hk : L.ksb s1 = L.ksb s) (hcp : L.cpu s1 = L.cpu s) {b : U64}
    (h : FootNA (L := L) Z s1 b) : FootNA (L := L) Z s b := by
  have hna := nodeAt_ksb (L := L) hk
  cases h with
  | node c _ hc' ho => simp only [hna] at ho; exact .node c _ hc' ho
  | cur _ ho => simp only [hcp, hna] at ho; exact .cur _ ho
  | cur2 _ ho => simp only [hcp, hna] at ho; exact .cur2 _ ho
  | tcb y _ hy ho => exact .tcb y _ hy ho
  | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
  | sc c hc' => exact .sc c hc'
  | sc2 c hc' => exact .sc2 c hc'
  | irq i hi => rw [hk]; exact .irq i hi
  | glob _ ho => rw [hk] at ho; exact .glob _ ho
  | vcpu v _ hv hw => exact .vcpu v _ hv hw
  | vs _ hb => rw [hk] at hb; exact .vs _ hb
  | ext _ hb => exact .ext _ hb

/-- The kernel-state base and core kept, and the slots' caps after `cdt::insert nc src dest` (A64 P1's `lrF` / `srcF`): `dest` holds `nc`, `src` its cap
or that cap with a full untyped index, every other `OS` slot its cap. -/
def InsSlotsA (st : machine.Store S) [L : LawfulStore st] (OS : Set U64) (s s' : S) (src dest : U64)
    (nc : capability.Cap) : Prop :=
  L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧ capA st s' dest = nc ∧ FullA (capA st s' src) (capA st s src) ∧
    ∀ y ∈ OS, y ≠ src → y ≠ dest → capA st s' y = capA st s y

/-- **What `cap_insert_dA` reads of `JEntA`** (module docstring). -/
structure InsBaseA (AR : A → HwRootA → Prop) (Z : XSetsA) (H : Heap) (OS : Set U64) (s : S) (a : A)
    (σ : State Unit) (m : McState) : Prop where
  j : JAtZAX (L := L) AR Z s a σ m
  os : OSOK H.tcbs H.omega H.frame OS
  /-- Every `OS` slot is canonical (P1 `DCan OS`; a case hypothesis, as `CnodeDelFullA`'s `hCan`). -/
  can : ∀ x ∈ OS, obj.sext48 x = ok x
  nodes : ∀ c ∈ Z.Cs, ∀ o : U64, o.val < 4288 → o.val % 8 = 0 → Aligned (L.nodeAt s c o)
  scAl : ∀ c ∈ Z.C, Aligned c
  vcAl : ∀ v ∈ Z.V, Aligned v
  footN : ∀ b, FootNA (L := L) Z s b → ¬ W7.CapW H.tcbs {b | InOS OS b} ∅ b
  ct : CtOff st (L.ksb s) OS s
  utRev : UtRev st OS s

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

theorem InsBaseA.of_jEntA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hCan : ∀ x ∈ OS, obj.sext48 x = ok x) :
    InsBaseA (L := L) AR Z H OS s a σ m :=
  ⟨E.j, E.sys.ent.os, hCan, bxi_nodes E.sys.ent.bxi, E.scAl, E.ap.vcAl, footN_offA E,
    E.sys.sysl.ct, E.sys.sysl.sys.stz.1.2.1⟩

theorem InsBaseA.keep (B : InsBaseA (L := L) AR Z H OS s a σ m) {s1 : S} {σ1 : State Unit}
    (J1 : JAtZAX (L := L) AR Z s1 a σ1 m) (hk : L.ksb s1 = L.ksb s) (hcp : L.cpu s1 = L.cpu s)
    (hO : OSKeep st OS s s1) : InsBaseA (L := L) AR Z H OS s1 a σ1 m := by
  refine ⟨J1, B.os, B.can, fun c hc o h1 h2 => ?_, B.scAl, B.vcAl,
    fun b hb => B.footN b (FootNA.of_ksbA hk hcp hb), fun y hy => ?_, fun u hu hut => ?_⟩
  · rw [nodeAt_ksb hk]; exact B.nodes c hc o h1 h2
  · rw [hk, hO.capA hy]; exact B.ct y hy
  · rw [hO.capA hu] at hut
    rw [revocable_congr (hO u hu).2.2.2]
    exact B.utRev u hu hut

/-- **`cap_insert_jA` from `InsBaseA`** (module docstring). -/
theorem cap_insert_jBA (B : InsBaseA (L := L) AR Z H OS s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true)
    (hsib : insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = false →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hno : CapObjOkA Z nc) (hptn : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) nc)
    (hrc : RootCopyA Z.th (L.mem s) nc) :
    cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧
        JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s' a σ' m ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains)
          (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))).par s' ∧
        (CapOkA σ.interruptIrqNode sd anc → ∀ n, SInvXA σ m n → SInvXA σ' m n) ∧
        SpecSlotA σ σ' ∧ InsSlotsA st OS s s' (cslotAddrA ss) (cslotAddrA sd) nc ∧
        WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ⦄ := by
  have hO := B.os
  have hP := B.j.1.place
  have hsS : IsSlotA Z.th (cslotAddrA ss) := AbsSlotA.isSlot hP hAs
  have hdS : IsSlotA Z.th (cslotAddrA sd) := AbsSlotA.isSlot hP hAd
  have hsG : cslotAddrA ss ∈ Z.G.chains.flatten := (hT.lk.members _).2 ⟨hsub _ hsS, hsn⟩
  have hdG : cslotAddrA sd ∉ Z.G.chains.flatten := fun m => ((hT.lk.members _).1 m).2 hdn
  have hsd : cslotAddrA ss ≠ cslotAddrA sd := fun e => hdG (e ▸ hsG)
  have F := hT.lk.lkF hO.nz
  have inOS : ∀ y ∈ Z.G.chains.flatten, y ∈ OS := fun y hy => ((hT.lk.members y).1 hy).1
  have hwr : cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ∧ InsSlotsA st OS s s' (cslotAddrA ss) (cslotAddrA sd) nc ⦄ := by
    unfold cdt.insert
    rw [capA_eq, bind_ok]
    exact WP.spec_mono (WP.spec_and (cdt.insert_with_cap.lrF (osokA hO) (LR.self s) (hsub _ hsS) (hsub _ hdS) hsd hdc
      rfl hsn hw (fun h => inOS _ (F.nxm _ hsG h)))
      (cdt.insert_with_cap.srcF hO (hsub _ hsS) (hsub _ hdS) hsd rfl hw (fun h => inOS _ (F.nxm _ hsG h))))
      fun _ ⟨⟨h1, _, h3, _, _, h6, _⟩, h7⟩ => ⟨h1, h1.1, h1.2.1, h3, h7, h6⟩
  refine WP.spec_mono (WP.spec_and (cap_insert_refinesA s σ Z.G B.j.1.st B.j.1.cdt hP hO hT hsub hnul
    hAs hAd hsn hdn hdc hwf hanc hw hn (Or.inl hal) hk hut hub hsib) hwr) ?_
  rintro s' ⟨⟨σ', hm, hst, hcdt, hT', hSS, hcs⟩, hw', hIS⟩
  refine ⟨σ', hm, B.j.of_slotWrites hw' (fun b hb' hb => B.footN b hb hb')
    (FootNA.aligned B.j.1 B.nodes B.scAl B.vcAl) _ hSS hst hcdt (fun y hy => ?_)
    (PtClosedA.ofTab (PtCapClosedA.of_ins hptn hcs) (TabClosedA.of_copy hcs hrc)), hT',
    fun hc n hI => SInvXA.capInsert hI hc hm, hSS, hIS, hw'⟩
  rcases hcs y hy with e | e | ⟨p, b, i, d, e⟩ <;> rw [e]
  · exact B.j.capObj hy
  · exact hno
  · exact ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), trivial⟩

open Classical in
/-- **`cap_insert_dA` from `InsBaseA`** (module docstring). -/
theorem cap_insert_dBA (B : InsBaseA (L := L) AR Z H OS s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ss sd : CslotPtr} (hAs : AbsSlotA Z.th ss) (hAd : AbsSlotA Z.th sd)
    (hsn : capAtA (L.mem s) (cslotAddrA ss) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA sd) = .Null)
    (hdc : obj.sext48 (cslotAddrA sd) = ok (cslotAddrA sd))
    {nc : capability.Cap} {anc : Fl4SpecA64.Cap} (hwf : CapWfA nc) (hanc : CapEqA nc anc)
    (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA ss)))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA ss)))
    (hut : isUtA (capA st s (cslotAddrA ss)) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA ss))
    (hsh : shapeA nc = shapeA (capA st s (cslotAddrA ss)))
    (hz : ∀ p t n, capA st s (cslotAddrA ss) ≠ .Zombie p t n)
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA ss)) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA ss)) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hdo : ¬ IrqNodeA (L.ksb s) (fl4Ptr sd.1) ∨ IrqCapA (absCapA nc))
    (hcv : CapValidA Z.th (capA st s (cslotAddrA ss)) → CapValidA Z.th nc)
    (hrd : RootDerivA nc (capA st s (cslotAddrA ss))) :
    cdt.insert st s nc (cslotAddrA ss) (cslotAddrA sd) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) anc ss sd σ).1 ∧
        JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
          (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))) } s' a σ' m ∧
        TreeA st OS (insG (cslotAddrA ss) (cslotAddrA sd) Z.G.chains)
          (insGA Z.G (cslotAddrA ss) (cslotAddrA sd)
            (insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))))).par s' ∧
        (∀ n, SInvXA σ m n → SInvXA σ' m n) ∧ SpecSlotA σ σ' ∧
        InsSlotsA st OS s s' (cslotAddrA ss) (cslotAddrA sd) nc ∧
        WritesIn st s s' (W7.CapW H.tcbs {b | InOS OS b} ∅) ⦄ := by
  have hsS : IsSlotA Z.th (cslotAddrA ss) := AbsSlotA.isSlot B.j.1.place hAs
  obtain ⟨_, -, hcr⟩ := B.j.1.st.getAbsA hAs
  have hov : NoOvA (capA st s (cslotAddrA ss)) := noOvA_of_wf hcr.1
  have hd := derivA_of _ _ (srA_shape hsh hov hcr.1 hsn hz) hbd
  have hno : CapObjOkA Z nc := (B.j.capObj hsS).of_shapeA hsh hcv
  have hptn : PtSrcA Z.th Z.S1 Z.T2 (L.mem s) nc := PtSrcA.of_shape hsS hsh
  have hoff : NodeOffA (L.ksb s) nc :=
    (NodeOffA.of_ctOff (B.ct _ (hsub _ hsS))).of_shapeA hsh
  have hokAnc : CapOkA σ.interruptIrqNode sd anc := by
    have h0 := capOk_insA B.j.1.irq hdo hoff
    cases nc with
    | PageTable p m asid va =>
      cases m
      · rw [← hanc]; exact h0
      · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp hanc
        refine ⟨fun irq hirq hsl => ?_, fun ⟨_, _, _, _, e⟩ => by cases e⟩
        have hi := h0.1 irq hirq hsl
        simp [IrqCapA, absCapA] at hi
    | _ => rw [← hanc]; exact h0
  have hub : isUtA (capA st s (cslotAddrA ss)) = true →
      insBA σ ss (absCapA nc) (absCapA (capA st s (cslotAddrA ss))) = true := fun hu =>
    insBA_of_orig (by rw [B.j.1.cdt.orig ss hAs]; exact revA_of_revocableA (B.utRev _ (hsub _ hsS) hu)) hd
  refine WP.spec_mono (cap_insert_jBA B hT hsub hnul hAs hAd hsn hdn hdc hwf hanc hw hn hal hk hut
    hub (hsib_ofA B.j.1.cdt hAs hd) hno hptn
    (RootCopyA.of_der hsS (by rw [capAtA_eq (st := st)]; exact hrd))) ?_
  rintro s' ⟨σ', hm, hJ, hT', hI, hSS, hIS, hw'⟩
  exact ⟨σ', hm, hJ, hT', hI hokAnc, hSS, hIS, hw'⟩

end

end

end Fl4ProofsA64.P3
