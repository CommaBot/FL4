/-
P3 (aarch64, A64-P3 S3 gen 7, ruling 12:26Z item 2): **the call-site discharges of `cap_insert_jA`'s case
hypotheses** `hub` / `hsib` / `hno` (`CapObjOkA`) / `CapOkA` — the A64 counterpart of x86's `MdbInv.sib`
(`P3/MdbInvIns`) and of the discharges at x86's `cap_insert` call sites (`TcbCaps`, `CtlIns`, `UntypedUtFull`).

* The invariant is **`CdtRelA.prev`** (`P3/StateRelA`, gen 7; x86 `MdbInv.orig`): every ghost parent's slot has its
  revocable bit set; spec side `SpecPOA` / `CdtRelA.po` (every `cdt` parent is an original cap). It is a field of
  the CDT relation, so `JAtZAX` carries it; it is kept by `CdtRelA.removeA` / `moveA` / `swapA` / `insertA` (hence
  across all five CSpace leaves: `empty_slot_jA`, `cap_move_jA`, `cap_swap_jA`, `cap_swap_for_delete_jA`,
  `cap_insert_jA`) and holds at `w0` (`CdtRelA.empty`, no parent).
* **`CdtRelA.origOfDesc`** (x86 `MdbInv.sib`'s core, `orig`): a slot with a descendant is an original cap.
* **`insBA_of_orig`**: from an original source, `insBA` is `should_be_parent_of` at `original = true`;
  **`derivA_of`** proves that from l4v's `same_region_as` of the two caps and the badge relation (a badged source's
  copy keeps the badge; x86 `hsh` / `hbd`, stated on the spec caps); the arch part holds as `absCapA` makes no SGI /
  SMC cap.
* **`hsib_ofA`** (x86 `MdbInv.sib`): in the sibling case the source has no descendants. **`hub_ofA`**: an untyped
  source makes `dest` its child (A64 P1's `UtRev` in `SysL`: untyped slots are revocable, so original).
* **`CapObjOkA.of_kindA`**: a cap of the source's kind and pointer names counted objects (from `JAtZAX.capObj`).
* `NodeOffA` / `NodeOffA.of_ctOff` (A64 P1's `CtOff` in `SysL`, slot 0) / `.of_kindA`, **`offNode_ofA`** (a pointer
  off FL4's IRQ-node slots is off the spec's IRQ node, `IrqRelA.node`), **`capOk_insA`** (`CapOkA` for the
  destination: off the IRQ node or an IRQ cap, and the new cap names no IRQ-node CNode).
* **`cap_insert_dA`**: `cap_insert_jA` with `hub`, `hsib`, `hno` and `CapOkA` discharged from `JEntA`, the spec
  caps' `same_region_as`, the badge relation, the kind (`kindA`) and the destination off the IRQ node (or an IRQ
  cap): S4's call sites owe no `cap_insert` debt beyond these decode-path facts and the leaf's own `hk` / `CapWfA`
  (x86 parity, ruling 12:26Z item 3), `hut` (`ensure_no_children`) and P1's tree facts.

No named premise. New module.
-/
import Fl4ProofsA64.P3.InsertA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64

noncomputable section

/-! ## The sibling fact (x86 `MdbInv.sib`) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **A slot with a descendant is an original cap** (x86 `MdbInv.sib`'s core: `MdbInv.orig`). -/
theorem CdtRelA.origOfDesc {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA}
    (hC : CdtRelA st th s σ G) {src : CslotPtr} (hs : AbsSlotA th src) {y : U64}
    (hy : Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA src)) : σ.isOriginalCap src = true := by
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.1 hy
  rw [hC.orig src hs]
  exact hC.prev _ _ hz

open Classical in
/-- From an original source, `insBA` is l4v's parent test at `original = true`. -/
theorem insBA_of_orig {σ : State Unit} {src : CslotPtr} {a asc : Fl4SpecA64.Cap}
    (ho : σ.isOriginalCap src = true)
    (hd : Fl4SpecA64.shouldBeParentOf asc true a (decide (Fl4SpecA64.isCapRevocable a asc))) :
    insBA σ src a asc = true := by
  unfold insBA
  exact decide_eq_true (by rw [ho]; exact hd)

open Classical in
/-- **The sibling case leaves the source childless** (x86 `MdbInv.sib`, `hsib` of `cap_insert_jA`). -/
theorem hsib_ofA {th : TypedHeapA} {s : S} {σ : State Unit} {G : MdbGhostA} (hC : CdtRelA st th s σ G)
    {src : CslotPtr} (hs : AbsSlotA th src) {a asc : Fl4SpecA64.Cap}
    (hd : Fl4SpecA64.shouldBeParentOf asc true a (decide (Fl4SpecA64.isCapRevocable a asc))) :
    insBA σ src a asc = false → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc G.par y (cslotAddrA src) := by
  intro hb y hy
  rw [insBA_of_orig (hC.origOfDesc hs hy) hd] at hb
  cases hb

/-- A64 P1's `revocable` read as `revA`. -/
theorem revA_of_revocableA {s : S} {u : U64} (h : obj.Slot.revocable st u s = ok true) : revA (L.mem s) u = true := by
  rw [revocable_eqA] at h
  have e : (281474976710656#u64 : U64) = RVB := rfl
  unfold revA; rw [e]; exact okinj h

end

/-! ## The parent test from the spec caps -/

open Classical in
/-- **l4v's parent test at an original source** from `same_region_as` and the badge relation (x86 `sbp_eq` with
`isPF_self` / `isPF_child`): the arch part holds as `absCapA` makes no SGI / SMC cap. -/
theorem derivA_of (c d : capability.Cap) (hsr : Fl4SpecA64.sameRegionAs (absCapA c) (absCapA d))
    (hbd : ∀ r b rs, (absCapA c = .endpointCap r b rs ∨ absCapA c = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA d) = b) :
    Fl4SpecA64.shouldBeParentOf (absCapA c) true (absCapA d)
      (decide (Fl4SpecA64.isCapRevocable (absCapA d) (absCapA c))) := by
  refine ⟨rfl, hsr, ?_⟩
  cases c with
  | Endpoint p b s r g gr =>
    intro hb
    have e := hbd _ _ _ (Or.inl rfl) hb
    refine ⟨e, ?_⟩
    have hd : Fl4SpecA64.isEpCap (absCapA d) = true := hsr.1
    cases d <;> simp only [absCapA, Fl4SpecA64.isEpCap, Bool.false_eq_true] at hd
    simp only [absCapA, Fl4SpecA64.capEpBadge] at e
    simp [absCapA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.capEpBadge, e]
  | Notification p b s r =>
    intro hb
    have e := hbd _ _ _ (Or.inr rfl) hb
    refine ⟨e, ?_⟩
    have hd : Fl4SpecA64.isNtfnCap (absCapA d) = true := hsr.1
    cases d <;> simp only [absCapA, Fl4SpecA64.isNtfnCap, Bool.false_eq_true] at hd
    simp only [absCapA, Fl4SpecA64.capEpBadge] at e
    simp [absCapA, Fl4SpecA64.isCapRevocable, Fl4SpecA64.capEpBadge, e]
  | _ => first | trivial | simp [absCapA, Fl4SpecA64.shouldBeArchParentOf, Fl4SpecA64.ArchCap.isSGISignalCap,
      Fl4SpecA64.ArchCap.isSMCCap]

/-! ## Discharges at `JEntA` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

open Classical in
/-- **An untyped source makes `dest` its child** (`hub` of `cap_insert_jA`): A64 P1's `UtRev` (in `SysL`) makes the
source revocable, hence original. -/
theorem hub_ofA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
    {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) {src : CslotPtr} (hs : AbsSlotA Z.th src)
    (hsO : cslotAddrA src ∈ OS) {nc : Fl4SpecA64.Cap}
    (hd : Fl4SpecA64.shouldBeParentOf (absCapA (capA st s (cslotAddrA src))) true nc
      (decide (Fl4SpecA64.isCapRevocable nc (absCapA (capA st s (cslotAddrA src)))))) :
    isUtA (capA st s (cslotAddrA src)) = true →
      insBA σ src nc (absCapA (capA st s (cslotAddrA src))) = true := fun hu =>
  insBA_of_orig (by rw [E.j.1.cdt.orig src hs]; exact revA_of_revocableA (E.sys.sysl.sys.stz.1.2.1 _ hsO hu)) hd

theorem ptrA_vcpuA (p : U64) : ptrA (.Vcpu p) = p := (okinj (ptrA_eq (.Vcpu p))).symm
theorem ptrA_eptA (p l : U64) (mp : Bool) (asid va : U64) : ptrA (.Ept p l mp asid va) = p :=
  (okinj (ptrA_eq (.Ept p l mp asid va))).symm
theorem ptrA_highA (p : U64) (mp : Bool) (asid : U64) : ptrA (.HighVSpace p mp asid) = p :=
  (okinj (ptrA_eq (.HighVSpace p mp asid))).symm
theorem ptrA_cnodeA (p r g b : U64) : ptrA (.CNode p r g b) = p := (okinj (ptrA_eq (.CNode p r g b))).symm

/-- **A cap of the source's kind and pointer names counted objects** (`hno` of `cap_insert_jA`, from
`JAtZAX.capObj` of the source). -/
theorem CapObjOkA.of_kindA {Z : XSetsA} {d c : capability.Cap} (hk : kindA d = kindA c) (hp : ptrA d = ptrA c)
    (h : CapObjOkA Z c) : CapObjOkA Z d := by
  refine ⟨fun p e => ?_, fun p l mp asid va e => ?_, fun p mp asid e => ?_⟩
  · subst e
    cases c with
    | Vcpu q => rw [ptrA_vcpuA, ptrA_vcpuA] at hp; subst hp; exact h.1 _ rfl
    | _ => simp [kindA] at hk
  · subst e
    cases c with
    | Ept q l' mp' asid' va' => rw [ptrA_eptA, ptrA_eptA] at hp; subst hp; exact h.2.1 _ _ _ _ _ rfl
    | _ => simp [kindA] at hk
  · subst e
    cases c with
    | HighVSpace q mp' asid' => rw [ptrA_highA, ptrA_highA] at hp; subst hp; exact h.2.2 _ _ _ rfl
    | _ => simp [kindA] at hk

/-- A CNode cap off FL4's IRQ-node slots (A64 P1's `CtOffP` at slot 0). -/
def NodeOffA (kb : U64) (c : capability.Cap) : Prop := ∀ p r g b, c = .CNode p r g b → ¬ IslN kb p

theorem NodeOffA.of_ctOff {kb : U64} {c : capability.Cap} (h : CtOffP kb c) : NodeOffA kb c := by
  intro p r g b e
  have := h.1 p r g b e 0#u64 (by simp)
  rwa [slotIdx0] at this

theorem NodeOffA.of_kindA {kb : U64} {d c : capability.Cap} (hk : kindA d = kindA c) (hp : ptrA d = ptrA c)
    (h : NodeOffA kb c) : NodeOffA kb d := by
  intro p r g b e
  subst e
  cases c with
  | CNode q r' g' b' => rw [ptrA_cnodeA, ptrA_cnodeA] at hp; subst hp; exact h _ _ _ _ rfl
  | _ => simp [kindA] at hk

/-- **A pointer off FL4's IRQ-node slots is off the spec's IRQ node** (`IrqRelA.node`). -/
theorem offNode_ofA {mem : U64 → U64} {ksb : U64} {σ : State Unit} (hI : IrqRelA mem ksb σ) {p : U64}
    (h : ¬ IrqNodeA ksb p) : OffNodeA σ.interruptIrqNode p.bv := by
  intro irq hirq e
  have h1 : irq.toNat < 5376 := hirq
  have h2 : irq.toNat < 8192 := irq.isLt
  have hv : (⟨BitVec.ofNat 64 irq.toNat⟩ : U64).val = irq.toNat := by
    show (BitVec.ofNat 64 irq.toNat).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨i, hiv⟩ : ∃ i : U64, i.val = irq.toNat := ⟨_, hv⟩
  have hn := hI.node i (by rw [hiv]; exact h1)
  have hb : BitVec.ofNat 13 i.val = irq := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    first
    | (rw [hiv]; exact Nat.mod_eq_of_lt h2)
    | (simp only [UScalar.val] at hiv ⊢; rw [hiv]; exact Nat.mod_eq_of_lt h2)
    | (have := hiv; simp at this ⊢; omega)
  rw [hb] at hn
  exact h ⟨i, by rw [hiv]; exact h1, (UScalar.eq_equiv_bv_eq _ _).2 (e.trans hn)⟩

/-- **`CapOkA` for an inserted cap** (module docstring): the destination CNode is off FL4's IRQ-node slots or the cap
is an IRQ cap, and the cap names no IRQ-node CNode. -/
theorem capOk_insA {mem : U64 → U64} {ksb : U64} {σ : State Unit} (hI : IrqRelA mem ksb σ) {pd : U64}
    {idd : List Bool} {nc : capability.Cap} (hdo : ¬ IrqNodeA ksb pd ∨ IrqCapA (absCapA nc))
    (hno : NodeOffA ksb nc) : CapOkA σ.interruptIrqNode (pd.bv, idd) (absCapA nc) := by
  refine ⟨fun irq hirq e => ?_, fun ⟨irq, hirq, n, g, e⟩ => ?_⟩
  · rcases hdo with h | h
    · exact absurd e (offNode_ofA hI h irq hirq)
    · exact h
  · cases nc with
    | CNode p r gs g' =>
      simp only [absCapA, Fl4SpecA64.Cap.cnodeCap.injEq] at e
      exact offNode_ofA hI (hno p r gs g' rfl) irq hirq e.1
    | _ => simp [absCapA] at e

open Classical in
/-- **`cap_insert_jA` with its call-site debts discharged** (module docstring; ruling 12:26Z item 2). -/
theorem cap_insert_dA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap}
    {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (hT : TreeA st OS Z.G.chains Z.G.par s)
    (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {ps : U64} {rs : Nat} (hps : Z.th ps = some (.cnode rs)) {ids : List Bool} (hls : ids.length = rs)
    {pd : U64} {rd : Nat} (hpd : Z.th pd = some (.cnode rd)) {idd : List Bool} (hld : idd.length = rd)
    (hsn : capAtA (L.mem s) (cslotAddrA (ps.bv, ids)) ≠ .Null)
    (hdn : capAtA (L.mem s) (cslotAddrA (pd.bv, idd)) = .Null)
    (hdc : obj.sext48 (cslotAddrA (pd.bv, idd)) = ok (cslotAddrA (pd.bv, idd)))
    {nc : capability.Cap} (hwf : CapWfA nc) (hw : CapRt.EncWf nc) (hn : nc ≠ .Null)
    (hal : UA nc (capA st s (cslotAddrA (ps.bv, ids))))
    (hk : SameBadgeKindA nc (capA st s (cslotAddrA (ps.bv, ids))))
    (hut : isUtA (capA st s (cslotAddrA (ps.bv, ids))) = true →
      ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc Z.G.par y (cslotAddrA (ps.bv, ids)))
    (hsr : Fl4SpecA64.sameRegionAs (absCapA (capA st s (cslotAddrA (ps.bv, ids)))) (absCapA nc))
    (hbd : ∀ r b rs, (absCapA (capA st s (cslotAddrA (ps.bv, ids))) = .endpointCap r b rs ∨
      absCapA (capA st s (cslotAddrA (ps.bv, ids))) = .notificationCap r b rs) → b ≠ 0 →
      Fl4SpecA64.capEpBadge (absCapA nc) = b)
    (hkd : kindA nc = kindA (capA st s (cslotAddrA (ps.bv, ids))))
    (hdo : ¬ IrqNodeA (L.ksb s) pd ∨ IrqCapA (absCapA nc)) :
    cdt.insert st s nc (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd)) ⦃ s' =>
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.capInsert (Z := Unit) (absCapA nc) (ps.bv, ids) (pd.bv, idd) σ).1 ∧
        JAtZAX (L := L) AR { Z with G := (insGA Z.G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))
          (insBA σ (ps.bv, ids) (absCapA nc) (absCapA (capA st s (cslotAddrA (ps.bv, ids)))))) } s' a σ' m ∧
        TreeA st OS (insG (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd)) Z.G.chains)
          (insGA Z.G (cslotAddrA (ps.bv, ids)) (cslotAddrA (pd.bv, idd))
            (insBA σ (ps.bv, ids) (absCapA nc) (absCapA (capA st s (cslotAddrA (ps.bv, ids)))))).par s' ∧
        ∀ n, SInvXA σ m n → SInvXA σ' m n ⦄ := by
  have hAs : AbsSlotA Z.th (ps.bv, ids) := ⟨ps, rfl, Or.inl (by rw [hls]; exact hps)⟩
  have hsS : IsSlotA Z.th (cslotAddrA (ps.bv, ids)) := AbsSlotA.isSlot E.j.1.place hAs
  have hd := derivA_of _ _ hsr hbd
  have hno : CapObjOkA Z nc := (E.j.capObj hsS).of_kindA hkd hal.ptr
  have hoff : NodeOffA (L.ksb s) nc :=
    (NodeOffA.of_ctOff (E.sys.sysl.ct _ (hsub _ hsS))).of_kindA hkd hal.ptr
  refine WP.spec_mono (cap_insert_jA E hT hsub hnul hps hls hpd hld hsn hdn hdc hwf hw hn hal hk hut
    (hub_ofA E hAs (hsub _ hsS) hd) (hsib_ofA E.j.1.cdt hAs hd) hno) ?_
  rintro s' ⟨σ', hm, hJ, hT', hI⟩
  exact ⟨σ', hm, hJ, hT', hI (capOk_insA E.j.1.irq hdo hoff)⟩

end

end

end Fl4ProofsA64.P3
