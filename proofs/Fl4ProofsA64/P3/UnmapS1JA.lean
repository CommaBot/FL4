/-
P3 (aarch64, A64-P3 S3 gen 28, ruling 23:55Z items 1–3): **the spec runs and helpers of the l4v unmap arms** (the
caps whose mapping names no FL4 root, and the unmapped Stage-2 frame); the tops are in `P3/UnmapL4vJA`. The x86
counterparts are `P3/VsUnmapDec`'s native unmap arms.

* **The spec runs**: `bind_memA` / `assert_memA` (one outcome of a bind / an assertion); **`perfPgUnmapU_memA`** /
  **`perfPtUnmapU_memA`** (l4v's `perform_pg_inv_unmap` / `perform_pt_inv_unmap` of an unmapped cap: the `None` arm
  does nothing, then the slot's cap is read and rewritten (`getCap` / `setCap` hypotheses; the rewrite is of the
  slot's own cap, which **`setCap_selfA`** shows changes nothing). Statements changed with the `return ()` → `pure ()`
  spec fix (`spec-return-audit.md` rows 1–2): they used to prove only the assertion); **`perfPgUnmapM_memA`** /
  **`perfPtUnmapM_memA`** (of a mapped cap: l4v's `unmap_page` / `unmap_page_table`, for the table the 512
  `store_pte`s and the cache clean, then the read and the write; `liftArch_memA`); **`perfS2UnmapU_memA`** (the Ext
  `.pageUnmap .stage2` of an unmapped Stage-2 frame: the cap write only).
* **`setCap_selfA`** (every outcome of `set_cap` of the cap a slot holds is the start state) and
  **`StateRelA.curA`** (a related slot's spec cap is FL4's abstract cap).
* **`JAtZAX.of_msA`**: a machine-state-only spec step keeps `JAtZAX`. **`setcap_coreA`**: after a step keeping the `OS`
  slots, `ksb` and `cpu`, the slot's abstract cap is `getCap`'s value and the in-place write keeps `JAtZAX` and the
  tree (`JAtZAX.of_setcapA`). **`unmap_postS1JA`**: the Stage-1 twin of `P3/UnmapTopJA`'s `unmap_postJA` — after an
  `UnmapRelA` unmap whose spec side changes only heap and machine state (`OutKmA`), FL4 is `ok a` or the unmap's
  flush, and some spec outcome is `JAtZAX`-related to the written state (`JAtZAX.of_s1ClearA`).
* **FL4's arms**: `page_unmapU_eqA` (an unmapped frame: restart, cap write), `pt_unmapU_eqA` (an unmapped final
  table).

No named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.UnmapDecJA
import Fl4ProofsA64.P3.FinVsJA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The spec runs -/

section spec
open Fl4Spec

/-- One outcome of a bind. -/
theorem bind_memA {σ α β : Type} {m : NonDet σ α} {f : α → NonDet σ β} {s : σ} {x : α × σ}
    (hx : x ∈ (m s).1) {r : β × σ} (hr : r ∈ (f x.1 x.2).1) : r ∈ ((m >>= f) s).1 := by
  rw [nd_bind_applyA]; exact ⟨x, hx, hr⟩

theorem assert_memA {σ : Type} {P : Prop} (h : P) (s : σ) : ((), s) ∈ (NonDet.assert P s).1 := ⟨h, rfl⟩

variable {σ1 σu σz σ5 σ3 : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {R : Fl4SpecA64.CapRights}
  {sz : Fl4SpecA64.VMPageSize} {dev : Bool} {cte : Fl4SpecA64.CslotPtr} {ac : Fl4SpecA64.ArchCap}
  {asid : Fl4SpecA64.Asid} {v : Fl4SpecA64.VSpaceRef} {t : Fl4SpecA64.PtType}

/-- l4v's `perform_pg_inv_unmap` of an unmapped frame cap: the `None` arm does nothing, then the slot's cap is read
and rewritten with the map data cleared (a no-op on a slot holding the invoked cap: `setCap_selfA`). -/
theorem perfPgUnmapU_memA (hg : (.archObjectCap ac, σ1) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ1).1)
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.updateMapData ac none)) cte σ1).1) :
    (([] : List Fl4SpecA64.Data), σ3) ∈
      (Fl4SpecA64.performPageInvocation (Z := Unit) (.pageUnmap (.frameCap p R sz dev none) cte) σ1).1 := by
  unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performPgInvUnmap
  dsimp only [Fl4SpecA64.ArchCap.acapMapData]
  refine bind_memA (x := ((), σ3)) ?_ (Set.mem_singleton _)
  refine bind_memA (x := ((), σ1)) (assert_memA rfl σ1) ?_
  exact bind_memA hg hs

/-- l4v's `perform_pg_inv_unmap` of a mapped frame cap: `unmap_page`, the slot's cap read, the cap write. -/
theorem perfPgUnmapM_memA (hu : ((), σu) ∈ (Fl4SpecA64.unmapPage (Z := Unit) sz asid v p σ1).1)
    (hg : (.archObjectCap ac, σu) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σu).1)
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.updateMapData ac none)) cte σu).1) :
    (([] : List Fl4SpecA64.Data), σ3) ∈
      (Fl4SpecA64.performPageInvocation (Z := Unit) (.pageUnmap (.frameCap p R sz dev (some (asid, v))) cte) σ1).1 := by
  unfold Fl4SpecA64.performPageInvocation Fl4SpecA64.performPgInvUnmap
  dsimp only [Fl4SpecA64.ArchCap.acapMapData, Fl4SpecA64.ArchCap.acapFsize, Fl4SpecA64.ArchCap.acapObj]
  refine bind_memA (x := ((), σ3)) ?_ (Set.mem_singleton _)
  refine bind_memA (x := ((), σ1)) (assert_memA rfl σ1) ?_
  exact bind_memA hu (bind_memA hg hs)

/-- The cap read of `perform_pt_inv_unmap` (`liftM the_arch_cap (get_cap …)`). -/
theorem liftArch_memA (hg : (.archObjectCap ac, σ1) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ1).1) :
    (ac, σ1) ∈ ((NonDet.liftM Fl4SpecA64.Cap.theArchCap (Fl4SpecA64.getCap (Z := Unit) cte)) σ1).1 := by
  unfold NonDet.liftM
  exact ⟨(.archObjectCap ac, σ1), hg, Set.mem_singleton _⟩

/-- l4v's `perform_pt_inv_unmap` of an unmapped table cap: the `None` arm does nothing, then the slot's cap is read
and rewritten with the map data cleared (as `perfPgUnmapU_memA`). -/
theorem perfPtUnmapU_memA (hg : (.archObjectCap ac, σ1) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ1).1)
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (Fl4SpecA64.updateMapData ac none)) cte σ1).1) :
    ((), σ3) ∈
      (Fl4SpecA64.performPageTableInvocation (Z := Unit) (.pageTableUnmap (.pageTableCap p t none) cte) σ1).1 := by
  have hl := liftArch_memA hg
  unfold Fl4SpecA64.performPageTableInvocation Fl4SpecA64.performPtInvUnmap
  dsimp only [Fl4SpecA64.ArchCap.acapMapData]
  refine bind_memA (x := ((), σ1)) (assert_memA rfl σ1) ?_
  exact bind_memA hl hs

/-- l4v's `perform_pt_inv_unmap` of a mapped table cap: `unmap_page_table`, the 512 `store_pte`s, the cache clean,
the slot's cap read, the cap write. -/
theorem perfPtUnmapM_memA (hu : ((), σu) ∈ (Fl4SpecA64.unmapPageTable (Z := Unit) asid v p σ1).1)
    (hz : ((), σz) ∈ (NonDet.mapMx (fun sl => Fl4SpecA64.storePte (Z := Unit) t sl .invalidPTE)
      (Fl4SpecA64.uptoEnumStep p (p + ((1 : Fl4SpecA64.Word) <<< Fl4SpecA64.pteBits))
        (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits t))) σu).1)
    (hm : ((), σ5) ∈ (Fl4SpecA64.doMachineOp (Z := Unit) (Fl4SpecA64.cleanCacheRange_PoU p
      (p + Fl4SpecA64.mask (Fl4SpecA64.ptBits t)) (Fl4SpecA64.addrFromPPtr p)) σz).1)
    (hg : (.archObjectCap ac, σ5) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ5).1) {sc : Fl4SpecA64.Cap}
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ5).1)
    (hsc : sc = .archObjectCap (Fl4SpecA64.updateMapData ac none)) :
    ((), σ3) ∈ (Fl4SpecA64.performPageTableInvocation (Z := Unit)
      (.pageTableUnmap (.pageTableCap p t (some (asid, v))) cte) σ1).1 := by
  subst hsc
  have hl := liftArch_memA hg
  unfold Fl4SpecA64.performPageTableInvocation Fl4SpecA64.performPtInvUnmap
  dsimp only [Fl4SpecA64.ArchCap.acapMapData, Fl4SpecA64.ArchCap.acapObj, Fl4SpecA64.ArchCap.acapPtType]
  refine bind_memA (x := ((), σ1)) (assert_memA rfl σ1) ?_
  exact bind_memA (x := (p, σ1)) (Set.mem_singleton _) (bind_memA hu (bind_memA (Set.mem_singleton _)
        (bind_memA hz (bind_memA hm (bind_memA hl hs)))))

/-- The Ext `.pageUnmap .stage2` of an unmapped Stage-2 frame cap: only the cap write (`extUnmappedFrame`). -/
theorem perfS2UnmapU_memA
    (hs : ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) (.archObjectCap (.frameCap p R sz dev none)) cte σ1).1) :
    (([] : List Fl4SpecA64.Data), σ3) ∈ (Fl4SpecA64.performExtVSpace (Z := Unit)
      (.pageUnmap .stage2 (.ext (.stage2FrameCap p R sz dev none)) cte) σ1).1 := by
  unfold Fl4SpecA64.performExtVSpace
  dsimp only
  refine bind_memA hs ?_
  exact Set.mem_singleton _

/-- **`set_cap` of the cap a slot already holds changes nothing**: every outcome is the start state. -/
theorem setCap_selfA {a : Fl4SpecA64.Cap} {sl : Fl4SpecA64.CslotPtr} {σ : Fl4SpecA64.State Unit}
    {r : Unit × Fl4SpecA64.State Unit}
    (hcn : ∀ sz cn, σ.kheap sl.1 = some (.cnode sz cn) → cn sl.2 = some a)
    (htc : ∀ t, σ.kheap sl.1 = some (.tcb t) → Fl4SpecA64.tcbCnodeMap t sl.2 = some a)
    (hr : r ∈ (Fl4SpecA64.setCap (Z := Unit) a sl σ).1) : r.2 = σ := by
  obtain ⟨oref, cref⟩ := sl
  obtain ⟨x, hx, hr⟩ := mem_bindA.1 hr
  obtain ⟨e1, e2⟩ := getObject_mem hx
  obtain ⟨obj, σ1⟩ := x
  simp only at e1 e2 hr hcn htc
  have key : ∀ o, o = obj →
      r ∈ ((Pure.pure o >>= fun o' => Fl4SpecA64.setObject (Z := Unit) oref o') σ1).1 → r.2 = σ := by
    intro o ho h
    obtain ⟨y, hy, h⟩ := mem_bindA.1 h
    obtain rfl : y = (o, σ1) := hy
    obtain ⟨o0, -, hr2⟩ := setObject_mem h
    rw [hr2, e1, ho, ← e2, Function.update_eq_self]
  have kfail : ∀ f : Fl4SpecA64.KernelObject → NonDet (Fl4SpecA64.State Unit) Unit,
      r ∈ ((NonDet.fail >>= f) σ1).1 → False := by
    intro f h
    obtain ⟨y, hy, -⟩ := mem_bindA.1 h
    exact absurd hy (Set.notMem_empty _)
  cases obj with
  | cnode sz cn =>
    have ha := hcn sz cn e2
    simp only at hr
    split_ifs at hr
    · exact key _ (by rw [Function.update_eq_self_iff.2 ha.symm]) hr
    · exact (kfail _ hr).elim
  | tcb t =>
    have ha := htc t e2
    simp only at hr
    split_ifs at hr <;>
      first
      | exact (kfail _ hr).elim
      | (refine key _ ?_ hr
         subst_vars
         simp [Fl4SpecA64.tcbCnodeMap, tcbIdx_eq, Fl4SpecA64.tcbStage2Slot, Fl4SpecA64.tcbHighVSpaceSlot] at ha
         subst_vars
         rfl)
  | _ =>
    try simp only at hr
    exact (kfail _ hr).elim

/-- The spec slot of a related slot holds the abstract cap of FL4's (as `getCap` reads it, for `setCap_selfA`). -/
theorem StateRelA.curA {th : TypedHeapA} {mem : U64 → U64} {σ : Fl4SpecA64.State Unit}
    (hR : StateRelA th mem σ) {sl : Fl4SpecA64.CslotPtr} (hs : AbsSlotA th sl) :
    ∃ c, CapEqA (capAtA mem (cslotAddrA sl)) c ∧
      (∀ sz cn, σ.kheap sl.1 = some (.cnode sz cn) → cn sl.2 = some c) ∧
      (∀ t, σ.kheap sl.1 = some (.tcb t) → Fl4SpecA64.tcbCnodeMap t sl.2 = some c) := by
  obtain ⟨o, idx⟩ := sl
  obtain ⟨p, e1, hc | ⟨ht, i, hi, e2⟩⟩ := hs
  · simp only at e1 hc; subst e1
    obtain ⟨cs, hk, -, hr⟩ := hR.cnode p _ hc
    obtain ⟨c, hc', hrel⟩ := hr idx rfl
    refine ⟨c, hrel.2, fun sz cn h => ?_, fun t h => ?_⟩
    · rw [hk] at h; cases h; exact hc'
    · rw [hk] at h; cases h
  · simp only at e1 e2; subst e1 e2
    obtain ⟨x, hk, hr⟩ := hR.tcb p ht
    obtain ⟨c, hc', hrel⟩ := hr i hi
    have hrel' : CapRelA (capAtA mem (cslotAddrA (specPtr p, Fl4SpecA64.tcbCnodeIndex i))) c := by
      unfold cslotAddrA; rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]; exact hrel
    refine ⟨c, hrel'.2, fun sz cn h => (by rw [hk] at h; cases h), fun t h => ?_⟩
    rw [hk] at h; cases h; exact hc'

end spec

/-! ## `JAtZAX` across a machine step, the cap write, a Stage-1 unmap -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}

/-- **A machine-state-only spec step keeps `JAtZAX`.** -/
theorem JAtZAX.of_msA (J : JAtZAX (L := L) AR Z s a σ m) {σ' : Fl4SpecA64.State Unit} (h : MsA σ σ') :
    JAtZAX (L := L) AR Z s a σ' m := by
  obtain ⟨ms, rfl⟩ := h
  obtain ⟨HG, hc, ho⟩ := KmA.globA (σ := σ) (σ' := { σ with machineState := ms }) ⟨σ.kheap, ms, rfl⟩
  exact J.of_spec { toSpecGlobA := HG, kh := fun _ _ => rfl, ext := fun _ _ e _ => e, cdt := hc, orig := ho }

variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

/-- An unmapped page-table cap of a table outside `T2` is a cap source. -/
theorem PtSrcA.unmPtA {th : TypedHeapA} {S1 T2 : Set U64} {mem : U64 → U64} {p x y : U64} (h : p ∉ T2) :
    PtSrcA th S1 T2 mem (.PageTable p false x y) :=
  fun _ _ _ _ e => by cases e; exact Or.inr (Or.inr ⟨rfl, h⟩)

set_option maxHeartbeats 1000000 in
/-- **The cap write after a step that keeps the slots** (module docstring): the invoked slot's abstract cap is
`getCap`'s value, and the in-place write keeps `JAtZAX` and the tree. -/
theorem setcap_coreCondA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hk : OSKeep st OS s s2) (hks : L.ksb s2 = L.ksb s)
    (hcpu : L.cpu s2 = L.cpu s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c0 c : capability.Cap}
    {sc : Fl4SpecA64.Cap} (hcap : capA st s (cslotAddrA cte) = c0) (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hua : UA c c0) (hok : CapObjOkA Z c) (hcn : c ≠ .Null) (hc0 : c0 ≠ .Null)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    {P : Prop} (hptc : P → PtSrcA Z.th Z.S1 Z.T2 (L.mem s2) c)
    (hrt : RootSetA (capAtA (L.mem s2) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s2) (cslotAddrA cte) c := by pt_nr) :
    ∃ s3 σ3, obj.Slot.set_cap st (cslotAddrA cte) s2 c = ok s3 ∧
      (∃ c', CapEqA c0 c' ∧ (c', σ2) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ2).1) ∧
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ2).1 ∧
      (P → JAtZAX (L := L) AR Z s3 a σ3 m) ∧ TreeA st OS Z.G.chains Z.G.par s3 := by
  have hos : cslotAddrA cte ∈ OS := RS.sub _ (hab.isSlot E.j.1.place)
  have hN := bxi_nodes E.sys.ent.bxi
  have e0 : capA st s2 (cslotAddrA cte) = c0 := (hk.capA hos).trans hcap
  obtain ⟨c', hg, -, hc'⟩ := StateRelA.getAbsA J2.1.st hab
  have e1 : capAtA (L.mem s2) (cslotAddrA cte) = c0 := e0
  rw [e1] at hc'
  obtain ⟨s3, σ3, hsc, hσ3, -, -, J3, T3, -⟩ := J2.of_setcapCondA E.sys.ent.os RS.sub
    (footNOff_ksA hks hcpu (footN_offA E)) (footNAl_ksA hks hcpu (FootNA.aligned E.j.1 hN E.scAl E.ap.vcAl))
    cte hab hEnc hca (hT.keepO hk) (fun y hy hn => by rw [hk.capA hy]; exact hnul y hy hn) hcn
    (by rw [e0]; exact hc0) (by rw [e0]; exact hua) hok hptc hrt hpt
  exact ⟨s3, σ3, hsc, ⟨c', hc', hg⟩, hσ3, J3, T3⟩

/-- **The cap write after a step that keeps the slots** (module docstring): the invoked slot's abstract cap is
`getCap`'s value, and the in-place write keeps `JAtZAX` and the tree. -/
theorem setcap_coreA (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (J2 : JAtZAX (L := L) AR Z s2 a σ2 m) (hk : OSKeep st OS s s2) (hks : L.ksb s2 = L.ksb s)
    (hcpu : L.cpu s2 = L.cpu s) (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) {c0 c : capability.Cap}
    {sc : Fl4SpecA64.Cap} (hcap : capA st s (cslotAddrA cte) = c0) (hEnc : CapRt.EncWf c) (hca : CapRelA c sc)
    (hua : UA c c0) (hok : CapObjOkA Z c) (hcn : c ≠ .Null) (hc0 : c0 ≠ .Null)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hptc : PtSrcA Z.th Z.S1 Z.T2 (L.mem s2) c)
    (hrt : RootSetA (capAtA (L.mem s2) (cslotAddrA cte)) c := by root_nr)
    (hpt : PtSetE Z.th (L.mem s2) (cslotAddrA cte) c := by pt_nr) :
    ∃ s3 σ3, obj.Slot.set_cap st (cslotAddrA cte) s2 c = ok s3 ∧
      (∃ c', CapEqA c0 c' ∧ (c', σ2) ∈ (Fl4SpecA64.getCap (Z := Unit) cte σ2).1) ∧
      ((), σ3) ∈ (Fl4SpecA64.setCap (Z := Unit) sc cte σ2).1 ∧
      JAtZAX (L := L) AR Z s3 a σ3 m ∧ TreeA st OS Z.G.chains Z.G.par s3 := by
  obtain ⟨s3, σ3, hsc, hg, hσ3, J3, T3⟩ := setcap_coreCondA E RS J2 hk hks hcpu cte hab hcap hEnc hca hua hok hcn hc0
    hT hnul (P := True) (fun _ => hptc) hrt hpt
  exact ⟨s3, σ3, hsc, hg, hσ3, J3 trivial, T3⟩

/-- **After a Stage-1 unmap** (module docstring; the Stage-1 twin of `unmap_postJA`). -/
theorem unmap_postS1JA {fl : Result A} {u : Result (S × A)} {mm : Fl4SpecA64.SMonad Unit Unit} (hmm : OutKmA mm)
    (J : JAtZAX (L := L) AR Z s a σ m) (hfa : ∀ w, FootA (L := L) Z s w → Aligned w)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) {T Ω Sg OS : Set U64} (hO : OSOK T Ω Sg OS)
    (hpOS : VsPgOffOSA Z OS) (h : UnmapRelA Z.Pp Z.S1 Z.Lv Z.X Z.Y σ st s a fl u (mm σ)) :
    ∃ (s2 : S) (fa : Result A) (σu : Fl4SpecA64.State Unit), (fa = ok a ∨ fa = fl) ∧
      u = (do let a1 ← fa; ok (s2, a1)) ∧ ((), σu) ∈ (mm σ).1 ∧ JAtZAX (L := L) AR Z s2 a σu m ∧
      OSKeep st OS s s2 ∧ L.ksb s2 = L.ksb s ∧ L.cpu s2 = L.cpu s := by
  rcases UnmapRelA.extE J.1.vs J.1.ext h with ⟨hu, hW⟩ |
      ⟨slot, ⟨p, hp, i, hi, rfl⟩, hu, ⟨-, ⟨⟨⟨⟩, σu⟩, hx0⟩, h3⟩, h4⟩
  · exact ⟨s, ok a, σ, Or.inl rfl, by rw [hu, bind_ok], by rw [hW]; exact Set.mem_singleton _, J,
      fun y _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have hal : Aligned (peAF p i) := peAF_alignedA (J.1.vs.al_mod hp) hi
    exact ⟨_, fl, σu, Or.inr rfl, hu, hx0,
      J.of_s1ClearA hfa hTO hp hi (hmm σ _ hx0) (h3 _ hx0).2 (h3 _ hx0).1 (h4 _ hx0),
      osKeep_ofA hO fun w hw hin => by
        rw [L.mem_wr _ _ _ _ hal hw, if_neg fun (e : peAF p i = w) => hpOS p i hi (Or.inr (Or.inr hp)) (e ▸ hin)],
      L.ksb_wr _ _ _, L.cpu_wr _ _ _⟩

end

/-! ## FL4's arms -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

set_option maxHeartbeats 400000 in
/-- FL4's `ARMPageUnmap` of an unmapped frame: the restart and the cap write. -/
theorem page_unmapU_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev isEpt call : Bool) (buf : U64)
    (ex : Aeneas.Std.Array obj.Slot 3#usize) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageUnmap length slot (.Frame fp sz rt dev false isEpt asid va)
        call buf ex =
      (do let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s3 ← obj.Slot.set_cap st slot s1 (.Frame fp sz rt dev false false 0#u64 0#u64)
          ok (core.result.Result.Ok (), s3, a)) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  have hne : ¬ fl4_abi.label.ARMPageUnmap = fl4_abi.label.ARMPageMap := by
    unfold fl4_abi.label.ARMPageUnmap fl4_abi.label.ARMPageMap; decide
  unfold vspace.decode_frame
  simp only [vspace.as_frame, hct, bind_ok, hne, eq_self_iff_true, if_true, ↓reduceIte, vspace.unmapped_frame,
    Bool.false_eq_true]
  rfl

set_option maxHeartbeats 400000 in
/-- FL4's `ARMPageTableUnmap` of a final unmapped table: the restart and the cap write. -/
theorem pt_unmapU_eqA {A : Type} (ar : machine.Arch A) (s : S) (a : A) (length : U64) (slot : obj.Slot)
    (ptr asid va buf : U64) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (hf : cdt.is_final_capability st s slot = ok true) :
    vspace.decode_page_table st ar s a fl4_abi.label.ARMPageTableUnmap length slot (.PageTable ptr false asid va)
        buf ex =
      (do let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
          let s3 ← obj.Slot.set_cap st slot s1 (.PageTable ptr false 0#u64 0#u64)
          ok (core.result.Result.Ok (), s3, a)) := by
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  unfold vspace.decode_page_table
  simp only [hct, hf, bind_ok, ↓reduceIte, Bool.false_eq_true]
  rfl

end

end

end Fl4ProofsA64.P3
