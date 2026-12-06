/-
P3 (aarch64, A64-P3 Stage 3, Plan B): **the VSpace scope's pins** (`DecPinA`, and `frameUnmapU`'s `hcs`) at the real
decode, one theorem per constructor of `VsScopeA`. Hypotheses: the front end's values (`FrontJA`) and the
constructor's FL4 decode-site facts; the provider instantiates the constructor's spec data with the front end's
(`cte := sl`, `exs := excaps`, `args := argsU`, `slbl := specLabelWord (archL …)`).

Two facts about the spec state are not consequences of `CapRelA` and are named premises of the arms that need them:
* [J] `hcan` (`ptUnmapS1`, `ptUnmapX`): the spec's mapped page-table cap at the invoked slot is the canonical
  representation `absCapA` of FL4's (`CapEqA` allows another virtual address at a 48-bit sign extension).
  `ptCanon_loA` discharges it for `va < 0xffff_0000_0000_0000`; a high-window table (`ptUnmapX`, `k = .high`) keeps it.
* `frameUnmapX`'s `hk2`: for a Stage-2 frame cap the root kind is `.stage2` (the decode's answer; the provider
  chooses it).

Spec finality (the `PageTableUnmap` arms) is derived from FL4's `is_final_capability` (`JSyscallA.finStA`).

Named premises: [J] `JSyscallA`, `hcan`. New module.
-/
import Fl4ProofsA64.P3.Stage3PinFrontA
import Fl4ProofsA64.P3.Stage3PinCnA
import Fl4ProofsA64.P3.Stage3DispVsA
import Fl4ProofsA64.P3.CnodeDecDelA
import Fl4ProofsA64.P3.CnodeMdbBridgeA
import Fl4ProofsA64.P3.UnmapDecJA
import Fl4ProofsA64.P3.VsTopFrA
import Fl4ProofsA64.P3.VsTopPtA
import Fl4ProofsA64.P3.VsFindA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-! ## The spec decoder at an arch cap -/

section dec

/-- The pin of an arch invocation from the arch decoder. -/
theorem DecPinA.of_archA {call : Bool} {th : TypedHeapA} {σ : State Unit} {slot : U64} {mi : MessageInfo}
    {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {args : List Data}
    (F : FrontPinA th σ slot mi sl c excaps buffer args) {ac : ArchCap} (hc : c = .archObjectCap ac)
    {l : Fl4Label} (hl : fl4LabelOf mi.miLabel = l) {ai : Fl4ArchInvocation}
    (h : ∀ cptr : CapRef, (.ok ai, σ) ∈
      ((fl4ArchDecodeInvocation (Z := Unit) call l args cptr sl ac excaps).run σ).1) :
    DecPinA call th σ slot (.invokeArchObject ai) := by
  refine ⟨_, _, _, _, _, _, F, fun cptr => ?_⟩
  have e : fl4DecodeInvocation (Z := Unit) call false mi.miLabel args cptr sl c excaps buffer =
      Fl4Spec.NonDetE.liftME Fl4Invocation.invokeArchObject
        (fl4ArchDecodeInvocation call (fl4LabelOf mi.miLabel) args cptr sl ac excaps) := by
    rw [hc]; rfl
  rw [e, hl]
  exact mem_liftME_okPinA (h cptr)

/-- A singleton outcome is a member. -/
theorem run_mem_pinA {α : Type} {m : Fl4SpecA64.SEMonad Unit α} {σ : State Unit} {x : Except SyscallError α}
    (h : m.run σ = ({(x, σ)}, False)) : (x, σ) ∈ (m.run σ).1 := by
  rw [h]; exact rfl

/-- **`ARMPageMap` of a plain frame whose first extra cap is no FL4 VSpace root is l4v's decoder** (a Stage-2 frame
cap there included; `dec_pgMap_specA` excludes every FL4 cap). -/
theorem dec_pgMap_vsA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (exs : List (Cap × CslotPtr)) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (mp : Option (Asid × VSpaceRef))
    (hN : ∀ c sl rest, exs = (c, sl) :: rest →
      (∀ q m, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q m))) ∧
        ∀ q m, c ≠ .archObjectCap (.ext (.highVSpaceCap q m))) :
    fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageMap) args xSlot cte (.frameCap p R sz dev mp) exs =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (decodeFrameInvocation (Z := Unit)
        (specLabelWord (archL .armPageMap)) args cte (.frameCap p R sz dev mp) exs) := by
  have h1 : ¬ (archL .armPageMap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
  have h2 : ¬ (archL .armPageMap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
  have h3 : ¬ (archL .armPageMap = archL .armPageUnmap) := fun h => by cases h
  unfold fl4ArchDecodeInvocation
  dsimp only
  rw [if_neg h1, if_neg h2, flushLbl_pgMapA, if_neg Bool.false_ne_true]
  by_cases h : archL .armPageMap = archL .armPageMap ∧ args.length > 2 ∧ exs.length > 0
  · rw [if_pos h]
    obtain ⟨⟨c, sl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
      cases exs with
      | nil => simp at h
      | cons e rest => exact ⟨e, rest, rfl⟩
    dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the]
    split
    · exact absurd rfl ((hN _ _ _ rfl).1 _ _)
    · exact absurd rfl ((hN _ _ _ rfl).2 _ _)
    · rfl
  · rw [if_neg h, if_neg h3]
    rfl

/-- **`ARMPageTableMap` of an unmapped table whose first extra cap is no FL4 VSpace root is l4v's decoder.** -/
theorem dec_ptMap_vsA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (exs : List (Cap × CslotPtr)) (p : ObjRef)
    (hN : ∀ c sl rest, exs = (c, sl) :: rest →
      (∀ q m, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q m))) ∧
        ∀ q m, c ≠ .archObjectCap (.ext (.highVSpaceCap q m))) :
    fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageTableMap) args xSlot cte
        (.pageTableCap p .normalPtT none) exs =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.spec (decodePageTableInvocation (Z := Unit)
        (specLabelWord (archL .armPageTableMap)) args cte (.pageTableCap p .normalPtT none) exs) := by
  unfold fl4ArchDecodeInvocation
  dsimp only
  by_cases h : archL .armPageTableMap = archL .armPageTableMap ∧ args.length > 1 ∧ exs.length > 0
  · rw [if_pos h]
    obtain ⟨⟨c, sl⟩, rest, rfl⟩ : ∃ e rest, exs = e :: rest := by
      cases exs with
      | nil => simp at h
      | cons e rest => exact ⟨e, rest, rfl⟩
    dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the]
    split
    · simp only [Fl4Spec.NonDetE.whenE, ne_eq, not_true_eq_false, ↓reduceIte, ndE_pure_bindA]
      split
      · exact absurd rfl ((hN _ _ _ rfl).1 _ _)
      · exact absurd rfl ((hN _ _ _ rfl).2 _ _)
      · rfl
    · rfl
  · rw [if_neg h]
    rfl

/-- **`hcan` below the high window**: for FL4 `va < 0xffff_0000_0000_0000` (every Stage-1 and Stage-2 address) the
spec's mapped page-table cap is `absCapA`. A high-window address is not determined by `CapEqA`. -/
theorem ptCanon_loA {p asid va : U64} {c : Cap} (h : CapEqA (.PageTable p true asid va) c)
    (hva : va.val < 0xffff000000000000) : c = absCapA (.PageTable p true asid va) := by
  obtain ⟨asid', va', rfl, has, hv⟩ := CapEqA.pt_mapped_iff.mp h
  have e : va.bv = va' := by
    rcases hv with h1 | ⟨h1, -⟩
    · exact h1
    · unfold unpack48A at h1
      split_ifs at h1
      · exact h1
      · have : (0xffff000000000000 : Nat) ≤ va.bv.toNat := by
          rw [h1, BitVec.toNat_or]; exact Nat.right_le_or
        have : va.bv.toNat = va.val := rfl
        omega
  rw [← e]
  simp [absCapA, mapDataA, has]

end dec

/-! ## At the syscall-entry record -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : State Unit} {m : McState}

/-- **The finality state facts at the syscall-entry record** (`DStateA.ofEntA`'s `FinStA` part). -/
theorem JSyscallA.finStA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m) :
    FinStA st Z.th OS Z.G.chains s σ := by
  have E0 := J.toJEntA
  have hT := J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  obtain ⟨G', par', lk', rng', kind', nl', cls', -, -⟩ := E0.sys.sysl.sys.stz.1.1
  exact
    { rel := E0.j.1.st
      place := E0.j.1.place
      cov := J.finCov
      lk := hT.lk
      rng := rng'.congr (lk'.chains_iff hT.lk E0.sys.ent.os.nz)
      kind := kind'
      cls := cls'
      zf := E0.sys.sysl.sys.stz.2.1
      nz := E0.sys.ent.os.nz
      sub := J.j5.2.1
      nul := J.j5.2.2
      fr := J.frBase
      irq := IrqRunA.ofP1 J.j5.1.2.1 }

/-- **The spec's finality of a page-table cap from FL4's test.** -/
theorem JSyscallA.finPtA (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    {sl : CslotPtr} (hab : AbsSlotA Z.th sl) {ptr asid va : U64} {mp : Bool}
    (hcap : capA st s (cslotAddrA sl) = .PageTable ptr mp asid va)
    (hf : cdt.is_final_capability st s (cslotAddrA sl) = ok true) :
    isFinalCap' (Z := Unit) (absCapA (.PageTable ptr mp asid va)) σ := by
  obtain ⟨⟨b, hb, e⟩, -⟩ := finalHypA (st := st) Z.th OS Z.G.chains s σ sl _ J.finStA hab hcap trivial
  have hw : cdt.is_final_capability st s (cslotAddrA sl) =
      cdt.is_final_capability_with_cap st s (cslotAddrA sl) (.PageTable ptr mp asid va) := by
    unfold cdt.is_final_capability
    rw [capA_eq, hcap, bind_ok]
  rw [← hw, hf] at hb
  exact e.1 (okinj hb).symm

variable {info : msginfo.MessageInfo} {buf slot : U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {mi : MessageInfo}
  {sl : CslotPtr} {c : Cap} {excaps : List (Cap × CslotPtr)} {buffer : Option ObjRef} {argsU : List U64}

/-- The spec's label of the invocation. -/
theorem FrontJA.labelA {th : TypedHeapA} (F : FrontJA st th s σ info buf slot extra mi sl c excaps buffer argsU)
    {lbl : U64} (hlab : info.label = lbl) {v : Nat} (hv : lbl.val = v) {l : Fl4Label} (e : labNA v = l) :
    fl4LabelOf mi.miLabel = l := by
  rw [F.lab, hlab, fl4LabelOf_bvA, hv, e]

/-- The invoked cap, not a mapped page table. -/
theorem FrontJA.absA {th : TypedHeapA} (F : FrontJA st th s σ info buf slot extra mi sl c excaps buffer argsU)
    {k : capability.Cap} (hcap : capA st s slot = k) (hne : ∀ p asid va, k ≠ .PageTable p true asid va) :
    c = absCapA k := by
  subst hcap; exact (F.cap.2.eq_abs hne).symm

/-- A first extra cap that is neither `Ept` nor `HighVSpace` is no FL4 VSpace root for the spec. -/
theorem FrontJA.noRootA {th : TypedHeapA} (F : FrontJA st th s σ info buf slot extra mi sl c excaps buffer argsU)
    {x0 : U64} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    ∀ c0 sl0 rest, excaps = (c0, sl0) :: rest →
      (∀ q m, c0 ≠ .archObjectCap (.ext (.stage2VSpaceCap q m))) ∧
        ∀ q m, c0 ≠ .archObjectCap (.ext (.highVSpaceCap q m)) := by
  intro c0 sl0 rest he
  have ex0 : x0 = exAtA extra 0 := okinj (hx0.symm.trans (exAtA_idx0 extra))
  obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [he])
  simp only [he, List.getElem_cons_zero] at hrel
  rw [← ex0] at hrel
  have h := hrel.2
  generalize capAtA (L.mem s) x0 = k at h hS1 hHi
  have key : ∀ (e : ExtArchCap), c0 = .archObjectCap (.ext e) → absCapA k = .archObjectCap (.ext e) := by
    intro e hc0
    rcases h.eq_or_pt with h1 | ⟨_, _, _, h1⟩
    · rw [← h1]; exact hc0
    · rw [hc0] at h1; cases h1
  constructor <;> intro q m hc0 <;> have k1 := key _ hc0 <;> cases k
  all_goals
    first
    | exact hS1 _ _ _ _ _ rfl
    | exact hHi _ _ _ rfl
    | (simp [absCapA, absFrameE] at k1; done)
    | skip
  all_goals (rename_i ept _ _; cases ept <;> simp [absCapA, absFrameE] at k1)

/-! ## The twelve arms -/

variable (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
include F

/-- `VsScopeA.frameMapS1`'s pin. -/
theorem frameMapS1_pinA (hlab : info.label = fl4_abi.label.ARMPageMap) {fp rt asid0 va0 : U64}
    {sz : capability.FrameSize} {dev mp call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev mp false asid0 va0)
    {x0 : U64} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    ∀ ivp, (decodeFrameInvocation (Z := Unit) (specLabelWord (archL .armPageMap)) (argsU.map UScalar.bv) sl
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) excaps).run σ =
        ({(.ok (.invokePage ivp), σ)}, False) →
      DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePage ivp))) := by
  intro ivp h
  have hc : c = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid0 va0)) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 49) (l := archL .armPageMap) (by simp [fl4_abi.label.ARMPageMap]) (by decide)) fun cptr =>
    run_mem_pinA ?_
  rw [dec_pgMap_vsA call _ cptr sl excaps _ _ _ _ _ (F.noRootA hx0 hS1 hHi)]
  exact run_liftME_okA h

/-- `VsScopeA.frameUnmapS1`'s pin. -/
theorem frameUnmapS1_pinA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev true false asid va)
    (hS1 : asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp)
      (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) sl)))) := by
  have hc : c = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (BitVec.ofNat 16 asid.val, va.bv))) := F.absA hcap (fun _ _ _ e => by cases e)
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 50) (l := archL .armPageUnmap) (by simp [fl4_abi.label.ARMPageUnmap]) (by decide)) fun cptr =>
    run_mem_pinA (dec_pgUnmap_specA call _ cptr sl excaps _ _ _ _ _ hS1)

/-- `VsScopeA.frameUnmapX`'s pin. `hk2`: the provider takes `k := .stage2` for a Stage-2 frame cap. -/
theorem frameUnmapX_pinA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev isEpt call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev true isEpt asid va) {k : ExtRootKind}
    (hkA : isEpt = false → asidRootKind σ (BitVec.ofNat 16 asid.val) = some k ∧ k ≠ .stage1)
    (hk2 : isEpt = true → k = .stage2) :
    DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace (.pageUnmap k (absFrameE isEpt (specPtr fp)
      (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 asid.val, va.bv))) sl))) := by
  have hc : c = .archObjectCap (absFrameE isEpt (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (BitVec.ofNat 16 asid.val, va.bv))) := F.absA hcap (fun _ _ _ e => by cases e)
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 50) (l := archL .armPageUnmap) (by simp [fl4_abi.label.ARMPageUnmap]) (by decide)) fun cptr =>
    run_mem_pinA (dec_pgUnmapA call _ cptr sl excaps isEpt _ _ _ _ _ _ hkA hk2)

/-- `VsScopeA.frameUnmapZ`'s pin. -/
theorem frameUnmapZ_pinA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt va : U64}
    {sz : capability.FrameSize} {dev call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev true false 0#u64 va) :
    DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp)
      (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv))) sl)))) := by
  have e0 : (0#u64 : U64).val = 0 := rfl
  exact frameUnmapS1_pinA F hlab hcap (Or.inl (by unfold asidRootKind; rw [e0, vspaceForAsid_zeroA]; rfl))

/-- `VsScopeA.frameUnmapS2Z`'s pin. -/
theorem frameUnmapS2Z_pinA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt va : U64}
    {sz : capability.FrameSize} {dev call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev true true 0#u64 va) :
    DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace (.pageUnmap .stage2 (.ext (.stage2FrameCap (specPtr fp)
      (vmRightsOfA rt) (frameSizeOfA sz) dev (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) sl))) := by
  have hc : c = .archObjectCap (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (BitVec.ofNat 16 (0#u64 : U64).val, va.bv)))) := F.absA hcap (fun _ _ _ e => by cases e)
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 50) (l := archL .armPageUnmap) (by simp [fl4_abi.label.ARMPageUnmap]) (by decide)) fun cptr =>
    run_mem_pinA (dec_pgUnmapS2A call _ cptr sl excaps _ _ _ _ _)

/-- `VsScopeA.frameUnmapU`'s pin. -/
theorem frameUnmapU_pinA (hlab : info.label = fl4_abi.label.ARMPageUnmap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev isEpt call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev false isEpt asid va) :
    DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePage (.pageUnmap (.frameCap (specPtr fp)
      (vmRightsOfA rt) (frameSizeOfA sz) dev none) sl)))) := by
  have he : isEpt = false := by
    have hw := F.cap.1
    rw [hcap] at hw
    cases isEpt
    · rfl
    · exact absurd (hw.2.2.1.2.2.2 rfl) Bool.false_ne_true
  subst he
  have hc : c = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 50) (l := archL .armPageUnmap) (by simp [fl4_abi.label.ARMPageUnmap]) (by decide)) fun cptr =>
    run_mem_pinA (dec_pgUnmap_specA call _ cptr sl excaps _ _ _ _ _ trivial)

/-- `VsScopeA.frameUnmapU`'s `hcs`: the invoked slot's cap after the caller's restart. -/
theorem frameUnmapU_hcsA (hR : StateRelA Z.th (L.mem s) σ) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev isEpt : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev false isEpt asid va) :
    ∀ x, σ.kheap σ.curThread = some (.tcb x) →
      getCap (Z := Unit) sl (stUpdA σ σ.curThread x .restart) =
        ({(.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none),
          stUpdA σ σ.curThread x .restart)}, False) := by
  intro x hx
  have he : isEpt = false := by
    have hw := F.cap.1
    rw [hcap] at hw
    cases isEpt
    · rfl
    · exact absurd (hw.2.2.1.2.2.2 rfl) Bool.false_ne_true
  subst he
  have hc : c = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  obtain ⟨p, hp1, hp⟩ := F.cnode
  obtain ⟨cs, hk, hwf, hsl⟩ := hR.cnode p _ hp
  obtain ⟨a0, ha, -⟩ := hsl sl.2 rfl
  have get : ∀ σ' : State Unit, σ'.kheap (specPtr p) = σ.kheap (specPtr p) →
      getCap (Z := Unit) (specPtr p, sl.2) σ' = ({(a0, σ')}, False) := fun σ' e =>
    getCap_cnodeA (e.trans hk) hwf ha
  have esl : sl = (specPtr p, sl.2) := by rw [← hp1]
  have ea : a0 = c := by
    have h1 := get σ rfl
    rw [← esl] at h1
    exact single_fstA (h1.symm.trans F.pin.hcap)
  have h2 := get (stUpdA σ σ.curThread x .restart)
    ((stUpd_keep (ts := .restart) hx hk (fun _ h => by cases h)).trans hk.symm)
  rw [← esl, ea, hc] at h2
  exact h2

/-- `VsScopeA.ptMapS1`'s pin. -/
theorem ptMapS1_pinA (hlab : info.label = fl4_abi.label.ARMPageTableMap) {ptr asid0 va0 : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr false asid0 va0)
    {x0 : U64} (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (hS1 : ∀ p l mp' asid va, capAtA (L.mem s) x0 ≠ .Ept p l mp' asid va)
    (hHi : ∀ p mp' asid, capAtA (L.mem s) x0 ≠ .HighVSpace p mp' asid) :
    ∀ ivp, (decodePageTableInvocation (Z := Unit) (specLabelWord (archL .armPageTableMap)) (argsU.map UScalar.bv) sl
        (.pageTableCap (specPtr ptr) .normalPtT (mapDataA false asid0 va0)) excaps).run σ =
        ({(.ok (.invokePageTable ivp), σ)}, False) →
      DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePageTable ivp))) := by
  intro ivp h
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  rw [show mapDataA false asid0 va0 = none from rfl] at h
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 47) (l := archL .armPageTableMap) (by simp [fl4_abi.label.ARMPageTableMap]) (by decide)) fun cptr =>
    run_mem_pinA ?_
  rw [dec_ptMap_vsA call _ cptr sl excaps _ (F.noRootA hx0 hS1 hHi)]
  exact run_liftME_okA h

/-- `VsScopeA.ptUnmapU`'s pin. -/
theorem ptUnmapU_pinA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap) {ptr asid va : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr false asid va)
    (hf : cdt.is_final_capability st s slot = ok true) :
    DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePageTable
      (.pageTableUnmap (.pageTableCap (specPtr ptr) .normalPtT none) sl)))) := by
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  rw [F.pin.hslot] at hcap hf
  have hfS := J.finPtA F.pin.habs hcap hf
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 48) (l := archL .armPageTableUnmap) (by simp [fl4_abi.label.ARMPageTableUnmap]) (by decide))
    fun cptr => run_mem_pinA (dec_ptUnmap_specA call _ cptr sl excaps _ none trivial hfS)

/-- `VsScopeA.ptUnmapS1`'s pin. [J] `hcan` (module docstring). -/
theorem ptUnmapS1_pinA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap) {ptr asid va : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hcan : c = absCapA (capA st s slot))
    (hf : cdt.is_final_capability st s slot = ok true)
    (hS1 : asidRootKind σ (BitVec.ofNat 16 asid.val) = none ∨
      asidRootKind σ (BitVec.ofNat 16 asid.val) = some .stage1) :
    DecPinA call Z.th σ slot (.invokeArchObject (.spec (.invokePageTable (.pageTableUnmap
      (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) sl)))) := by
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) := by
    rw [hcan, hcap]; rfl
  rw [F.pin.hslot] at hcap hf
  have hfS := J.finPtA F.pin.habs hcap hf
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 48) (l := archL .armPageTableUnmap) (by simp [fl4_abi.label.ARMPageTableUnmap]) (by decide))
    fun cptr => run_mem_pinA (dec_ptUnmap_specA call _ cptr sl excaps _ _ hS1 hfS)

/-- `VsScopeA.ptUnmapX`'s pin. [J] `hcan` (module docstring). -/
theorem ptUnmapX_pinA
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st R) s a σ m)
    (hlab : info.label = fl4_abi.label.ARMPageTableUnmap) {ptr asid va : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr true asid va)
    (hcan : c = absCapA (capA st s slot))
    (hf : cdt.is_final_capability st s slot = ok true) {k : ExtRootKind}
    (hk : asidRootKind σ (BitVec.ofNat 16 asid.val) = some k) (hk1 : k ≠ .stage1) :
    DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace (.tableUnmap k
      (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) sl))) := by
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT (some (BitVec.ofNat 16 asid.val, va.bv))) := by
    rw [hcan, hcap]; rfl
  rw [F.pin.hslot] at hcap hf
  have hfS := J.finPtA F.pin.habs hcap hf
  exact DecPinA.of_archA F.pin hc (F.labelA hlab (v := 48) (l := archL .armPageTableUnmap) (by simp [fl4_abi.label.ARMPageTableUnmap]) (by decide))
    fun cptr => run_mem_pinA (dec_ptUnmapA call _ cptr sl excaps _ _ _ hk hk1 hfS)

/-- `VsScopeA.frameMapHi`'s pin. -/
theorem frameMapHi_pinA (hlab : info.label = fl4_abi.label.ARMPageMap) {fp rt asid va : U64}
    {sz : capability.FrameSize} {dev mp call : Bool}
    (hcap : capA st s slot = .Frame fp sz rt dev mp false asid va)
    {x0 p1 asid1 : U64} {mp1 : Bool} (hx : vspace.extra extra 0#usize = ok (some x0))
    (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1)
    {vaddr rightsMask attr : U64} (hlen : msgLenA info buf ≥ 3#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    (h1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok rightsMask)
    (h2 : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok attr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageMap (Z := Unit) sl (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
        vaddr.bv rightsMask.bv attr.bv)).run σ) :
    ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace iv)) := by
  intro iv hiv
  have hc : c = .archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  -- the three words
  have h3 : 3 ≤ argsU.length := by
    have := F.len
    have : (3#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
    have : (3#u64 : U64).val = 3 := rfl
    omega
  obtain ⟨y0, y1, y2, rest, rfl⟩ : ∃ y0 y1 y2 rest, argsU = y0 :: y1 :: y2 :: rest := by
    match argsU, h3 with
    | y0 :: y1 :: y2 :: rest, _ => exact ⟨y0, y1, y2, rest, rfl⟩
  have e0 : y0 = vaddr := okinj ((F.args 0#u64 y0 rfl).symm.trans h0)
  have e1 : y1 = rightsMask := okinj ((F.args 1#u64 y1 rfl).symm.trans h1)
  have e2 : y2 = attr := okinj ((F.args 2#u64 y2 rfl).symm.trans h2)
  subst e0 e1 e2
  -- the extra cap
  have hread := extra0_eqA (exAtA_idx0 extra)
  rw [hx] at hread
  have hne : exAtA extra 0 ≠ 0#u64 ∧ x0 = exAtA extra 0 := by
    by_cases h : exAtA extra 0 = 0#u64
    · rw [if_pos h] at hread; cases okinj hread
    · rw [if_neg h] at hread; exact ⟨h, Option.some.inj (okinj hread)⟩
  obtain ⟨y, erest, hexc⟩ : ∃ y erest, excaps = y :: erest := by
    cases h : excaps with
    | nil => exact absurd (F.extra.2.2 0 (by simp [h]) (by omega)) hne.1
    | cons y erest => exact ⟨y, erest, rfl⟩
  have hy : y.1 = extRootCapA .high (specPtr p1) (asidDataA mp1 asid1) := by
    obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hexc])
    simp only [hexc, List.getElem_cons_zero] at hrel
    rw [← hne.2, capAtA_eq (st := st), hx0c] at hrel
    exact (hrel.2.eq_abs (fun _ _ _ e => by cases e)).symm
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 49) (l := archL .armPageMap) (by simp [fl4_abi.label.ARMPageMap]) (by decide)) fun cptr => ?_
  have e : fl4ArchDecodeInvocation (Z := Unit) call (archL .armPageMap) ((y0 :: y1 :: y2 :: rest).map UScalar.bv)
      cptr sl (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) excaps =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeHighPageMap (Z := Unit) sl (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
          y0.bv y1.bv y2.bv) := by
    have a1 : ¬ (archL .armPageMap = Fl4Label.ext .armPageDeriveSubframe) := fun h => by cases h
    have a2 : ¬ (archL .armPageMap = Fl4Label.ext .armPageTestAndClearAccessed) := fun h => by cases h
    unfold fl4ArchDecodeInvocation
    dsimp only
    rw [if_neg a1, if_neg a2, flushLbl_pgMapA, if_neg Bool.false_ne_true]
    rw [if_pos (by rw [hexc]; simp)]
    subst hexc
    dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the, List.map_cons]
    rw [hy]
    rfl
  rw [e, ← hD]
  exact hiv

/-- `VsScopeA.frameDeriveSub`'s pin. -/
theorem frameDeriveSub_pinA (hlab : info.label = fl4_abi.label.ARMPageDeriveSubframe) {fp rt asid va : U64}
    {mp e call : Bool} (hcap : capA st s slot = .Frame fp .Large rt false mp e asid va) (xSlot : CapRef)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageDeriveSubframe) (argsU.map UScalar.bv) xSlot sl
      (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) excaps).run σ) :
    ∀ iv, (.ok (.deriveSubframe iv), σ) ∈ D.1 → DecPinA call Z.th σ slot (.invokeArchObject (.deriveSubframe iv)) := by
  intro iv hiv
  have hc : c = .archObjectCap (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false
      (mapDataA mp asid va)) := F.absA hcap (fun _ _ _ e => by cases e)
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 55) (l := .ext .armPageDeriveSubframe)
    (by simp [fl4_abi.label.ARMPageDeriveSubframe]) (by decide)) fun cptr => ?_
  rw [dec_deriveSubA call _ cptr sl e _ _ _ _ _ excaps]
  rw [hD, dec_deriveSubA call _ xSlot sl e _ _ _ _ _ excaps] at hiv
  exact hiv

/-- `VsScopeA.ptMapHi`'s pin. -/
theorem ptMapHi_pinA (hlab : info.label = fl4_abi.label.ARMPageTableMap) {ptr asid0 va0 : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr false asid0 va0)
    {x0 p1 asid1 : U64} {mp1 : Bool} (hx : vspace.extra extra 0#usize = ok (some x0))
    (hx0c : capA st s x0 = .HighVSpace p1 mp1 asid1) {vaddr : U64} (hlen : msgLenA info buf ≥ 2#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageTableMap (Z := Unit) sl (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) vaddr.bv)).run σ) :
    ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace iv)) := by
  intro iv hiv
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  have h2 : 2 ≤ argsU.length := by
    have := F.len
    have : (2#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
    have : (2#u64 : U64).val = 2 := rfl
    omega
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, argsU = y0 :: y1 :: rest := by
    match argsU, h2 with
    | y0 :: y1 :: rest, _ => exact ⟨y0, y1, rest, rfl⟩
  have e0 : y0 = vaddr := okinj ((F.args 0#u64 y0 rfl).symm.trans h0)
  subst e0
  have hread := extra0_eqA (exAtA_idx0 extra)
  rw [hx] at hread
  have hne : exAtA extra 0 ≠ 0#u64 ∧ x0 = exAtA extra 0 := by
    by_cases h : exAtA extra 0 = 0#u64
    · rw [if_pos h] at hread; cases okinj hread
    · rw [if_neg h] at hread; exact ⟨h, Option.some.inj (okinj hread)⟩
  obtain ⟨y, erest, hexc⟩ : ∃ y erest, excaps = y :: erest := by
    cases h : excaps with
    | nil => exact absurd (F.extra.2.2 0 (by simp [h]) (by omega)) hne.1
    | cons y erest => exact ⟨y, erest, rfl⟩
  have hy : y.1 = extRootCapA .high (specPtr p1) (asidDataA mp1 asid1) := by
    obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hexc])
    simp only [hexc, List.getElem_cons_zero] at hrel
    rw [← hne.2, capAtA_eq (st := st), hx0c] at hrel
    exact (hrel.2.eq_abs (fun _ _ _ e => by cases e)).symm
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 47) (l := archL .armPageTableMap)
    (by simp [fl4_abi.label.ARMPageTableMap]) (by decide)) fun cptr => ?_
  have e : fl4ArchDecodeInvocation (Z := Unit) call (archL .armPageTableMap) ((y0 :: y1 :: rest).map UScalar.bv)
      cptr sl (.pageTableCap (specPtr ptr) .normalPtT none) excaps =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeHighPageTableMap (Z := Unit) sl (.pageTableCap (specPtr ptr) .normalPtT none)
          (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) y0.bv) := by
    unfold fl4ArchDecodeInvocation
    subst hexc
    obtain ⟨vc, xsl⟩ := y
    simp only at hy
    subst hy
    simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < rest.length + 1 + 1 by omega,
      and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, NonDetE.whenE, ne_self_iff_false,
      ndE_pure_bindA, extRootCapA]
    rfl
  rw [e, ← hD]
  exact hiv

/-- `VsScopeA.ptMapS2`'s pin. -/
theorem ptMapS2_pinA (hlab : info.label = fl4_abi.label.ARMPageTableMap) {ptr asid0 va0 : U64} {call : Bool}
    (hcap : capA st s slot = .PageTable ptr false asid0 va0)
    {x0 vp vasid vva : U64} (hx : vspace.extra extra 0#usize = ok (some x0))
    (hx0c : capA st s x0 = .Ept vp 0#u64 true vasid vva) {vaddr : U64} (hlen : msgLenA info buf ≥ 2#u64)
    (h0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok vaddr)
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageTableMap (Z := Unit) sl (.pageTableCap (specPtr ptr) .normalPtT none)
        (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) vaddr.bv)).run σ) :
    ∀ iv, (.ok (.extVSpace iv), σ) ∈ D.1 → DecPinA call Z.th σ slot (.invokeArchObject (.extVSpace iv)) := by
  intro iv hiv
  have hc : c = .archObjectCap (.pageTableCap (specPtr ptr) .normalPtT none) :=
    F.absA hcap (fun _ _ _ e => by cases e)
  have h2 : 2 ≤ argsU.length := by
    have := F.len
    have : (2#u64 : U64).val ≤ (msgLenA info buf).val := by scalar_tac
    have : (2#u64 : U64).val = 2 := rfl
    omega
  obtain ⟨y0, y1, rest, rfl⟩ : ∃ y0 y1 rest, argsU = y0 :: y1 :: rest := by
    match argsU, h2 with
    | y0 :: y1 :: rest, _ => exact ⟨y0, y1, rest, rfl⟩
  have e0 : y0 = vaddr := okinj ((F.args 0#u64 y0 rfl).symm.trans h0)
  subst e0
  have hread := extra0_eqA (exAtA_idx0 extra)
  rw [hx] at hread
  have hne : exAtA extra 0 ≠ 0#u64 ∧ x0 = exAtA extra 0 := by
    by_cases h : exAtA extra 0 = 0#u64
    · rw [if_pos h] at hread; cases okinj hread
    · rw [if_neg h] at hread; exact ⟨h, Option.some.inj (okinj hread)⟩
  obtain ⟨y, erest, hexc⟩ : ∃ y erest, excaps = y :: erest := by
    cases h : excaps with
    | nil => exact absurd (F.extra.2.2 0 (by simp [h]) (by omega)) hne.1
    | cons y erest => exact ⟨y, erest, rfl⟩
  have hy : y.1 = extRootCapA .stage2 (specPtr vp) (asidDataA true vasid) := by
    obtain ⟨ps, -, -, -, hrel⟩ := F.extra.2.1 0 (by simp [hexc])
    simp only [hexc, List.getElem_cons_zero] at hrel
    rw [← hne.2, capAtA_eq (st := st), hx0c] at hrel
    exact (hrel.2.eq_abs (fun _ _ _ e => by cases e)).symm
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (v := 47) (l := archL .armPageTableMap)
    (by simp [fl4_abi.label.ARMPageTableMap]) (by decide)) fun cptr => ?_
  have e : fl4ArchDecodeInvocation (Z := Unit) call (archL .armPageTableMap) ((y0 :: y1 :: rest).map UScalar.bv)
      cptr sl (.pageTableCap (specPtr ptr) .normalPtT none) excaps =
      Fl4Spec.NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeS2PageTableMap (Z := Unit) sl (.pageTableCap (specPtr ptr) .normalPtT none)
          (extRootCapA .stage2 (specPtr vp) (asidDataA true vasid)) y0.bv) := by
    unfold fl4ArchDecodeInvocation
    subst hexc
    obtain ⟨vc, xsl⟩ := y
    simp only at hy
    subst hy
    simp only [List.length_cons, List.length_map, gt_iff_lt, Nat.zero_lt_succ, show 1 < rest.length + 1 + 1 by omega,
      and_self, ↓reduceIte, List.getElem?_cons_zero, Fl4SpecA64.the, NonDetE.whenE, ne_self_iff_false,
      ndE_pure_bindA, extRootCapA]
    rfl
  rw [e, ← hD]
  exact hiv

omit F

/-- `VsScopeA.asidAssign`'s pin (from the arm's own spec decode; any free ASID is one outcome). -/
theorem asidAssign_pinA {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (F : FrontJA st Z.th s σ info buf slot extra mi sl c excaps buffer argsU)
    (hlab : info.label = fl4_abi.label.ARMASIDPoolAssign)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    {p base : U64} (hpool : capA st s slot = .AsidPool p base) {block call cd fp : Bool}
    {dst : CslotPtr} (hd0 : AbsSlotA Z.th dst)
    (hex : vspace.extra extra 0#usize = ok (some (cslotAddrA dst)))
    {k : ExtRootKind} {root oldAsid oldVa : U64}
    (hcap : capA st s (cslotAddrA dst) = assignUnmappedA k root oldAsid oldVa)
    (htab : ∀ hi : U64, hi.val = base.val / 512 → L.mem s (atAF (L.ksb s) hi) = p)
    (hp0 : p ≠ 0#u64) {i : U64} (hsearch : vspace.decode_loop1 st s base p 0#u64 = ok i) (hfull : i ≠ 512#u64)
    (hcov : SlotCov st OS s slot) (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS)
    (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x) :
    DecPinA call Z.th σ slot (.invokeArchObject (assignInvA k (specPtr p) dst
      (asidOfA (core.num.U64.wrapping_add base i)))) := by
  have hsl := F.pin.hslot
  rw [hsl] at hpool hcov
  obtain ⟨-, -, -, -, -, -, -, -, -, hmem, -⟩ := JSyscallA.asidAssignA (J := J) (hA := hA) (hM := hM) (hPl := hPl)
    (hfm := hfm) (hnvm := hnvm) (cte := sl) (hab := F.pin.habs) (p := p) (base := base) (hpool := hpool)
    (length := msgLenA info buf) (buf := buf) (block := block) (call := call) (cd := cd) (fp := fp) (ex := extra)
    (dst := dst) (hd := hd0) (hex := hex) (k := k) (root := root) (oldAsid := oldAsid) (oldVa := oldVa)
    (hcap := hcap) (htab := htab) (hp0 := hp0) (i := i) (hsearch := hsearch) (hfull := hfull) (hcov := hcov)
    (hext := hext) (hSC := hSC)
  have hc : c = .archObjectCap (.asidPoolCap (specPtr p) (asidOfA base)) := by
    rw [← hsl] at hpool
    exact F.absA hpool (fun _ _ _ e => by cases e)
  -- the first extra cap is the unassigned root
  have hread := extra0_eqA (exAtA_idx0 extra)
  rw [hex] at hread
  have hne : exAtA extra 0 ≠ 0#u64 ∧ cslotAddrA dst = exAtA extra 0 := by
    by_cases h : exAtA extra 0 = 0#u64
    · rw [if_pos h] at hread; cases okinj hread
    · rw [if_neg h] at hread; exact ⟨h, Option.some.inj (okinj hread)⟩
  obtain ⟨⟨c0, sl0⟩, erest, hexc⟩ : ∃ y erest, excaps = y :: erest := by
    cases h : excaps with
    | nil => exact absurd (F.extra.2.2 0 (by simp [h]) (by omega)) hne.1
    | cons y erest => exact ⟨y, erest, rfl⟩
  obtain ⟨ps, hth, hsp, hxa, hrel⟩ := F.extra.2.1 0 (by simp [hexc])
  simp only [hexc, List.getElem_cons_zero] at hth hsp hxa hrel
  have hP := J.j.1.place
  have esl : sl0 = dst := cslotAddrA_inj hP ⟨ps, hsp, Or.inl hth⟩ hd0 (hxa.symm.trans hne.2.symm)
  have ec0 : c0 = .archObjectCap (assignRootCapA k (specPtr root) none) := by
    rw [← hne.2, capAtA_eq (st := st), hcap] at hrel
    rw [← (hrel.2.eq_abs (by cases k <;> simp [assignUnmappedA]))]
    cases k <;> rfl
  refine DecPinA.of_archA F.pin hc (F.labelA hlab (lbl := fl4_abi.label.ARMASIDPoolAssign)
    (Fl4ProofsA64.P0.Consts.fl4_abi.label.ARMASIDPoolAssign.val_eq) (l := archL .armASIDPoolAssign) (by decide))
    fun cptr => ?_
  rw [hexc, ec0, esl]
  exact hmem call _ cptr sl erest

end

end

end Fl4ProofsA64.P3
