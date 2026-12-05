/-
P3 (aarch64, A64-P3 S3 gen 39d): **Stage-2, `ArmHighVSpace` and `is_ept` `ARMPageMap`** — FL4's
`vspace::decode_page_map` (`vspace.rs` 731–785), `ept::map_frame` (`ept.rs` 196–245) and
`vspace::decode_high_page_map` (`vspace.rs` 787–852) against `fl4ArchDecodeInvocation` at label 49
(`ARMPageMap`), `decodeS2PageMap` (`Ext/Stage2`) and `decodeHighPageMap` (`Ext/ArmHighVSpace`),
followed by `set_thread_state Restart` and `performExtVSpace (.map …)`, with `VsTopPostA`.

* **Ext root checks**: `extRootCapA`, `checkExtRoot_mappedA`, `checkExtRoot_unmappedA`, `ExtRootPostA`,
  `find_high_asidA`, `check_high_vspaceA`, `ept_rootA`.
* **Stage-2 leaf descriptor**: `s2LeafCA`, `s2LeafC_factsA`, `make_s2_leaf_specA`, `s2_leaf_relA`
  (`ept::make_s2_leaf` against `DescRelE` / `S2AttrE` and `makeUserPte`; kernel-only rights give `0` /
  `invalidPTE`).
* **Table/root updates & installs**: `ExtVsRelA.of_ptWriteMapE`, `ExtVsRelA.of_rootWriteMapE`,
  `VsRelA.of_hiWriteMapE`, `ept_lookup_slot_mapA`, `lookup_pt_slot_hiA`, `install_s2_leaf_mapA`,
  `install_page_hiA`.
* **Arms and combined top**: `s2_map_frame_jA` (`ept::map_frame` vs `decodeS2PageMapAt`),
  `hi_map_frame_jA` (`decode_high_page_map` vs `decodeHighPageMap`), `page_map_all_jA` (all frame and
  extra-cap combinations for `ARMPageMap`, retiring `NoExtXA` and `e = false` via `CapWfA`).

Named premises: `ArchKeepsA` [P], `S2IpaE` [P] (standing). No new named premise.
-/
import Fl4ProofsA64.P3.VsLeafShrA
import Fl4ProofsA64.P3.VsFlushA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Ext root checks -/

section extRoot
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {s : S} {σ : State Unit}

def extRootCapA (k : ExtRootKind) (ptr : ObjRef) (asid : Option Asid) : Cap :=
  .archObjectCap (.ext (if k = .stage2 then .stage2VSpaceCap ptr asid else .highVSpaceCap ptr asid))

theorem checkExtRoot_mappedA {k : ExtRootKind} (hk : k ≠ .stage1) (ptr : ObjRef) (asid : Asid) (arg : Nat) :
    (checkExtRoot (Z := Unit) k (extRootCapA k ptr (some asid)) arg).run σ =
      ({((match extRootResX σ k asid with
          | .error e => .error (.failedLookup false e)
          | .ok r => if r = ptr then .ok (ptr, asid) else .error (.invalidCapability arg) :
            Except SyscallError (ObjRef × Asid)), σ)}, False) := by
  have h1 : (checkExtRoot (Z := Unit) k (extRootCapA k ptr (some asid)) arg) = (do
      let r ← lookupErrorOnFailure false (findExtRoot k asid)
      NonDetE.whenE (r ≠ ptr) (NonDetE.throwError (.invalidCapability arg))
      NonDetE.returnOk (ptr, asid)) := by
    cases k with
    | stage1 => exact (hk rfl).elim
    | stage2 => rfl
    | high => rfl
  rw [h1]
  rcases h : extRootResX σ k asid with e | r
  · exact run_bind_errorA (lefo_errA (by rw [findExtRoot_runX, h])) _
  · rw [run_bind_okA (lefo_okA (by rw [findExtRoot_runX, h]))]
    by_cases he : r = ptr
    · subst r
      simp only [if_pos rfl, NonDetE.whenE, ne_self_iff_false, ↓reduceIte, ndE_pure_bindA]
      rfl
    · simp only [NonDetE.whenE, ne_eq, he, not_false_eq_true, ↓reduceIte, NonDetE.throwError, ndE_throw_bindA]
      rfl

theorem checkExtRoot_unmappedA (k : ExtRootKind) (ptr : ObjRef) (arg : Nat) :
    (checkExtRoot (Z := Unit) k (extRootCapA k ptr none) arg).run σ =
      ({(.error (.invalidCapability arg), σ)}, False) := by
  cases k <;> rfl

theorem vspaceForAsid_of_checkExtRootA {k : ExtRootKind} {ptr asid : U64} {mp : Bool} {arg : Nat}
    (hk : k ≠ .stage1)
    (h : (checkExtRoot (Z := Unit) k (extRootCapA k (specPtr ptr) (asidDataA mp asid)) arg).run σ =
      ({(.ok (specPtr ptr, asidOfA asid), σ)}, False)) :
    vspaceForAsid (asidOfA asid) σ = some (specPtr ptr) := by
  cases mp
  · rw [asidDataA, if_neg Bool.false_ne_true, checkExtRoot_unmappedA] at h
    have e := congrArg Prod.fst h
    simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq] at e
    cases e.1
  · rw [asidDataA, if_pos rfl, checkExtRoot_mappedA hk] at h
    rcases hr : extRootResX σ k (asidOfA asid) with e | r
    · rw [hr] at h; dsimp only at h
      have e' := congrArg Prod.fst h
      simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq] at e'
      cases e'.1
    · rw [hr] at h; dsimp only at h
      by_cases he : r = specPtr ptr
      · subst he; exact (extRootResX_okE hr).1
      · rw [if_neg he] at h
        have e' := congrArg Prod.fst h
        simp only [Set.singleton_eq_singleton_iff, Prod.mk.injEq] at e'
        cases e'.1

def ExtRootPostA (k : ExtRootKind) (ptr asid arg : U64) (mp : Bool) (roots : Set U64)
    (σ : State Unit) (r : core.result.Result (U64 × U64) error.Exc) : Prop :=
  let D := (checkExtRoot (Z := Unit) k (extRootCapA k (specPtr ptr) (asidDataA mp asid)) arg.val).run σ
  match r with
  | .Ok v => v = (ptr, asid) ∧ ptr ∈ roots ∧ asid ≠ 0#u64 ∧
    D = ({(.ok (specPtr ptr, asidOfA asid), σ)}, False)
  | .Err e => ∃ e', D = ({(.error e', σ)}, False) ∧ VsErrRelA e e'

private theorem ept_find_err_loc {asid : U64} (h16 : asid.val < 65536) :
    ept.find st s asid ⦃ r => ∀ e, r = .Err e → e = .InvalidRoot ⦄ := by
  unfold ept.find
  refine WP.spec_bind (find_asid_raw_errA s h16) fun r hr => ?_
  rcases r with w | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    split
    · exact (WP.spec_ok _).2 fun e h => by injection h with h; exact h.symm
    · exact (WP.spec_ok _).2 fun e h => by cases h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    intro e' h
    injection h with h
    exact hr e rfl |> fun he => h ▸ he

theorem find_high_asidA
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    {asid : U64} (h16 : asid.val < 65536) :
    vspace.find_high_asid st s asid ⦃ r =>
      match r with
      | .Ok w => w ∈ Y ∧ extRootResX σ .high (asidOfA asid) = .ok (specPtr w)
      | .Err e => e = .InvalidRoot ∧ extRootResX σ .high (asidOfA asid) = .error .invalidRoot ⦄ := by
  obtain ⟨r, hr, hraw, herr⟩ := spec_ex_fd (WP.spec_and (find_asid_rawA (st := st) R h16)
    (find_asid_raw_errA (st := st) s h16))
  unfold vspace.find_high_asid
  rw [hr, bind_ok]
  rcases r with w | e
  · obtain ⟨hs, hk⟩ := rawKindE R hX hraw
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, rtag, rhigh]
    by_cases h2 : tagA w = 2
    · rw [(tagNE w 2 2#u64 rfl).2 h2]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok, lift, untagE, WP.spec_ok]
      rcases hk with ⟨h0, -⟩ | ⟨h1, -, -⟩ | ⟨-, hy, hk⟩
      · omega
      · omega
      · exact ⟨hy, extRootResX_okX hs hk⟩
    · have ne : (w &&& 3#u64) ≠ 2#u64 := fun e => h2 ((tagNE w 2 2#u64 rfl).1 e)
      rw [if_pos (bne_iff_ne.2 ne)]
      refine (WP.spec_ok _).2 ⟨rfl, extRootResX_errX hs ?_⟩
      rcases hk with ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨h, -, -⟩
      · rw [hk]; decide
      · rw [hk]; decide
      · exact (h2 h).elim
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    have hn : vspaceForAsid (asidOfA asid) σ = none := hraw
    exact ⟨herr _ rfl, by simp [extRootResX, hn]⟩

private theorem extRootPost_invalidA {k : ExtRootKind} {p asid arg : U64} {roots : Set U64}
    {mp : Bool} (h : (checkExtRoot (Z := Unit) k (extRootCapA k (specPtr p) (asidDataA mp asid))
      arg.val).run σ = ({(.error (.invalidCapability arg.val), σ)}, False)) :
    ExtRootPostA k p asid arg mp roots σ (.Err (.Sys (.InvalidCapability arg))) :=
  ⟨_, h, Or.inr ⟨arg, rfl, rfl⟩⟩

theorem check_high_vspaceA
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (p asid arg : U64) (mp : Bool) (h16 : asid.val < 65536) :
    vspace.check_high_vspace st s (.HighVSpace p mp asid) arg ⦃ r =>
      ExtRootPostA .high p asid arg mp Y σ r ⦄ := by
  cases mp
  · exact (WP.spec_ok _).2 (extRootPost_invalidA (checkExtRoot_unmappedA .high (specPtr p) arg.val))
  simp only [vspace.check_high_vspace, ↓reduceIte]
  refine WP.spec_bind (find_high_asidA R hX h16) fun r hr => ?_
  have hd := checkExtRoot_mappedA (σ := σ) (k := .high) (by decide) (specPtr p) (asidOfA asid) arg.val
  rcases r with w | e
  · simp only [hr.2] at hd
    dsimp only
    by_cases he : w = p
    · subst w
      rw [if_neg (by simp)]
      exact (WP.spec_ok _).2 ⟨rfl, hr.1, fun hz => by
        subst asid
        simp [extRootResX, asidOfA, vspaceForAsid_zeroA] at hr, by simpa only [asidDataA, if_true, if_pos rfl] using hd⟩
    · rw [if_pos (bne_iff_ne.2 he)]
      exact (WP.spec_ok _).2 (extRootPost_invalidA (by
        simpa only [asidDataA, if_true, if_neg (fun h => he (specPtr_inj h))] using hd))
  · cases hr.1
    exact (WP.spec_ok _).2 ⟨.failedLookup false .invalidRoot, by simpa only [asidDataA, if_true, hr.2] using hd, Or.inl ⟨rfl, trivial⟩⟩

theorem ept_rootA
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (hX : ∀ r ∈ X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))))
    (p asid va arg : U64) (mp : Bool) (h16 : asid.val < 65536) :
    ept.root st s (.Ept p 0#u64 mp asid va) arg ⦃ r => ExtRootPostA .stage2 p asid arg mp X σ r ⦄ := by
  cases mp
  · exact (WP.spec_ok _).2 (extRootPost_invalidA (checkExtRoot_unmappedA .stage2 (specPtr p) arg.val))
  simp only [ept.root, ↓reduceIte]
  refine WP.spec_bind (WP.spec_and (ept_findE R hX h16) (ept_find_err_loc (st := st) (s := s) h16))
    fun r ⟨⟨hok, herr⟩, hErr⟩ => ?_
  have hd := checkExtRoot_mappedA (σ := σ) (k := .stage2) (by decide) (specPtr p) (asidOfA asid) arg.val
  rcases r with w | e
  · obtain ⟨hw, hD⟩ := hok w rfl
    rw [show (BitVec.ofNat 16 asid.val) = asidOfA asid from rfl] at hD
    simp only [hD] at hd
    simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases he : w = p
    · subst w
      rw [if_neg (by simp)]
      exact (WP.spec_ok _).2 ⟨rfl, hw, fun hz => by
        subst asid
        simp [extRootResX, asidOfA, vspaceForAsid_zeroA] at hD, by simpa only [asidDataA, if_true, if_pos rfl] using hd⟩
    · rw [if_pos (bne_iff_ne.2 he)]
      exact (WP.spec_ok _).2 (extRootPost_invalidA (by
        simpa only [asidDataA, if_true, if_neg (fun h => he (specPtr_inj h))] using hd))
  · have hD := herr e rfl
    rw [show (BitVec.ofNat 16 asid.val) = asidOfA asid from rfl] at hD
    rw [hD] at hd
    cases hErr e rfl
    simp only [core.result.Result.map_err, bind_ok, ept.root.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc,
      ept.root.closure.Insts.CoreOpsFunctionFnOnceTupleLookupFaultExc.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨.failedLookup false .invalidRoot, hd, Or.inl ⟨rfl, trivial⟩⟩

end extRoot

/-! ## Stage-2 leaf descriptor -/

section s2Leaf

/-- The constant (non-address) bits of `ept.make_s2_leaf` for `rw` (true = RW, false = RO), `cache`
(true = normal WB + inner shareable, false = device), `pg` (true = 4 KiB page), `xn` (execute-never). -/
def s2LeafCA (rw cache pg xn : Bool) : Nat :=
  (if pg then 3 else 1) ||| (if cache then 60 ||| 768 else 0) |||
  (if rw then 192 else 64) ||| 1024 ||| (if xn then 18014398509481984 else 0)

theorem s2LeafC_factsA (rw cache pg xn : Bool) :
    (s2LeafCA rw cache pg xn &&& 281474976706560 = 0) ∧
    (s2LeafCA rw cache pg xn).testBit 0 = true ∧
    (s2LeafCA rw cache pg xn).testBit 1 = pg ∧
    (s2LeafCA rw cache pg xn / 64) % 4 = (if rw then 3 else 1) ∧
    (s2LeafCA rw cache pg xn / 4) % 16 = (if cache then 15 else 0) ∧
    (s2LeafCA rw cache pg xn).testBit 54 = xn := by
  cases rw <;> cases cache <;> cases pg <;> cases xn <;> decide

theorem make_s2_leaf_zeroA (paddr vm attr shift : U64) (cr : Bool)
    (h1 : vm ≠ capability.VM_READ_WRITE) (h2 : vm ≠ capability.VM_READ_ONLY) :
    ept.make_s2_leaf paddr vm cr attr shift = ok 0#u64 := by
  unfold ept.make_s2_leaf
  rw [if_neg h1, if_neg h2]

set_option maxHeartbeats 1000000 in
theorem make_s2_leaf_valA (paddr vm attr shift : U64) (cr : Bool)
    (hvm : vm = capability.VM_READ_WRITE ∨ vm = capability.VM_READ_ONLY) :
    ept.make_s2_leaf paddr vm cr attr shift ⦃ e =>
      e.val = (paddr.val &&& 281474976706560) |||
        s2LeafCA (decide (vm = capability.VM_READ_WRITE)) (attr.bv.getLsbD 0)
          (decide (shift = 12#u64)) (attr.bv.getLsbD 2 || !cr) ⦄ := by
  have hxn : vspace.exec_never attr cr = ok (attr.bv.getLsbD 2 || !cr) := by
    unfold vspace.exec_never
    simp only [lift, bind_ok]
    rw [and_pow_neA attr 2 (by decide) _ (by unfold fl4_abi.consts.arm_vm_attr.EXECUTE_NEVER; decide)]
    cases attr.bv.getLsbD 2 <;> cases cr <;> rfl
  have hv : ept.ADDR_MASK = vspace.ADDR_MASK := by unfold ept.ADDR_MASK vspace.ADDR_MASK; rfl
  have e12 : ept.PAGE_BITS = 12#u64 := by unfold ept.PAGE_BITS; rfl
  have hor : ∀ a b c : U64, (a ||| b) ||| c = a ||| (b ||| c) := fun a b c =>
    UScalar.eq_of_val_eq (by simp only [UScalar.val_or, Nat.lor_assoc])
  have hne : capability.VM_READ_ONLY ≠ capability.VM_READ_WRITE := by
    unfold capability.VM_READ_ONLY capability.VM_READ_WRITE; decide
  unfold ept.make_s2_leaf
  rcases hvm with rfl | rfl
  · rw [if_pos rfl]
    simp only [eq_of_spec_fd P0.Consts.ept.S2_AP_RW.spec, hxn,
      eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_NORMAL_WB.spec, eq_of_spec_fd P0.Consts.ept.S2_SH_INNER.spec,
      eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_DEVICE.spec, eq_of_spec_fd P0.Consts.ept.D_VALID.spec,
      eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec, eq_of_spec_fd P0.Consts.ept.S2_AF.spec,
      eq_of_spec_fd P0.Consts.ept.S2_XN.spec, lift, bind_ok, hv, e12, decide_true]
    rw [and_pow_neA attr 0 (by decide) _ (by unfold fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE; decide)]
    generalize attr.bv.getLsbD 0 = b0
    generalize (attr.bv.getLsbD 2 || !cr) = xn
    by_cases hs : shift = 12#u64
    · simp only [hs, decide_true, ↓reduceIte]
      cases b0 <;> cases xn <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hor]
         refine (WP.spec_ok _).2 ?_
         rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
         congr 1)
      all_goals decide
    · simp only [hs, decide_false, ↓reduceIte]
      cases b0 <;> cases xn <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hor]
         refine (WP.spec_ok _).2 ?_
         rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
         congr 1)
      all_goals decide
  · rw [if_neg hne, if_pos rfl]
    simp only [eq_of_spec_fd P0.Consts.ept.S2_AP_RO.spec, hxn,
      eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_NORMAL_WB.spec, eq_of_spec_fd P0.Consts.ept.S2_SH_INNER.spec,
      eq_of_spec_fd P0.Consts.ept.S2_MEMATTR_DEVICE.spec, eq_of_spec_fd P0.Consts.ept.D_VALID.spec,
      eq_of_spec_fd P0.Consts.ept.D_TABLE_OR_PAGE.spec, eq_of_spec_fd P0.Consts.ept.S2_AF.spec,
      eq_of_spec_fd P0.Consts.ept.S2_XN.spec, lift, bind_ok, hv, e12, decide_eq_false hne]
    rw [and_pow_neA attr 0 (by decide) _ (by unfold fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE; decide)]
    generalize attr.bv.getLsbD 0 = b0
    generalize (attr.bv.getLsbD 2 || !cr) = xn
    by_cases hs : shift = 12#u64
    · simp only [hs, decide_true, ↓reduceIte]
      cases b0 <;> cases xn <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hor]
         refine (WP.spec_ok _).2 ?_
         rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
         congr 1)
      all_goals decide
    · simp only [hs, decide_false, ↓reduceIte]
      cases b0 <;> cases xn <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hor]
         refine (WP.spec_ok _).2 ?_
         rw [UScalar.val_or, UScalar.val_and, Fl4ProofsA64.P0.Consts.vspace.ADDR_MASK.val_eq]
         congr 1)
      all_goals decide

theorem s2_leaf_relA {G : U64 → Nat → Prop} {e paddr vm attr : U64} {sz : capability.FrameSize}
    {cr : Bool} {R : VMRights} (hcr : cr = decide (Rights.allowRead ∈ R))
    (hvm : vm = capability.VM_READ_WRITE ∨ vm = capability.VM_READ_ONLY)
    (he : e.val = (paddr.val &&& 281474976706560) |||
      s2LeafCA (decide (vm = capability.VM_READ_WRITE)) (attr.bv.getLsbD 0)
        (decide (psA sz = 12#u64)) (attr.bv.getLsbD 2 || !cr))
    (hal : paddr.val % 2 ^ (psA sz).val = 0) (hpa : paddr.val < 2 ^ 44) :
    e ≠ 0#u64 ∧
    DescRelE G (psA sz).val e (makeUserPte paddr.bv (attribsFromWord attr.bv) (vmRightsOfA vm) R (frameSizeOfA sz)) ∧
    S2AttrE (psA sz).val e (makeUserPte paddr.bv (attribsFromWord attr.bv) (vmRightsOfA vm) R (frameSizeOfA sz)) := by
  obtain ⟨hC, h0, h1, hap, hma, h54⟩ := s2LeafC_factsA (decide (vm = capability.VM_READ_WRITE))
    (attr.bv.getLsbD 0) (decide (psA sz = 12#u64)) (attr.bv.getLsbD 2 || !cr)
  obtain ⟨hy1, hy2⟩ := landM_A paddr.val
  have hlow := orC_lowA (C := s2LeafCA (decide (vm = capability.VM_READ_WRITE)) (attr.bv.getLsbD 0)
    (decide (psA sz = 12#u64)) (attr.bv.getLsbD 2 || !cr)) hy1
  rw [← he] at hlow
  have tb : ∀ i, dBitA e i = e.val.testBit i := fun _ => rfl
  have hb0 : dBitA e 0 = true := by rw [tb, he, Nat.testBit_or, tbM_lowA hy1 (by norm_num), h0]; rfl
  have hb1 : dBitA e 1 = decide (psA sz = 12#u64) := by
    rw [tb, he, Nat.testBit_or, tbM_lowA hy1 (by norm_num), h1]; simp
  have h12 : 12 ≤ (psA sz).val := by rcases psA_valA sz with h | h | h <;> omega
  have hal12 : paddr.val % 4096 = 0 := by
    have hd : (4096 : Nat) ∣ 2 ^ (psA sz).val := by
      rw [show (4096 : Nat) = 2 ^ 12 by norm_num]; exact Nat.pow_dvd_pow 2 h12
    rw [← Nat.mod_mod_of_dvd paddr.val hd, hal, Nat.zero_mod]
  have hd : dAddrA e = paddr := UScalar.eq_of_val_eq (by
    show (e &&& 281474976706560#u64).val = paddr.val
    rw [UScalar.val_and, he, show (281474976706560#u64 : U64).val = 281474976706560 from rfl,
      orC_MA hy1 hy2 hC, nat_and_M hal12 (by omega)])
  have hapE : apA e = if decide (vm = capability.VM_READ_WRITE) then 3 else 1 := by
    unfold apA; rw [← hap]; omega
  have hmaE : (e.val / 4) % 16 = if attr.bv.getLsbD 0 then 15 else 0 := by
    rw [← hma]; omega
  have h54E : dBitA e 54 = (attr.bv.getLsbD 2 || !cr) := by
    rw [tb, he, orC_hiA hy2 (by norm_num), h54]
  have hne0 : e ≠ 0#u64 := fun hz => by subst hz; simp [dBitA] at hb0
  have hsm : decide (frameSizeOfA sz = .armSmallPage) = decide ((psA sz).val = 12) := by
    cases sz <;> decide
  have hpg : decide (psA sz = 12#u64) = decide ((psA sz).val = 12) := by
    cases sz <;> decide
  have hbase : paddr.bv = baseShE e (psA sz).val := by
    unfold baseShE
    rw [hd]
    apply BitVec.eq_of_toNat_eq
    have hlt : (psA sz).val < 64 := by rcases psA_valA sz with h | h | h <;> omega
    have hpow : 2 ^ (psA sz).val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hlt
    have hm : (~~~(BitVec.ofNat 64 (2 ^ (psA sz).val - 1))).toNat = 2 ^ 64 - 2 ^ (psA sz).val := by
      rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.toNat_and, hm]
    show paddr.val = paddr.val &&& (2 ^ 64 - 2 ^ (psA sz).val)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < (psA sz).val
    · have hp0 : paddr.val.testBit i = false := by
        have hd : 2 ^ (i + 1) ∣ 2 ^ (psA sz).val := Nat.pow_dvd_pow 2 (by omega)
        have hmod : paddr.val % 2 ^ (i + 1) = 0 := by
          rw [← Nat.mod_mod_of_dvd paddr.val hd, hal, Nat.zero_mod]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : paddr.val / 2 ^ i % 2 = 0 := by
          have : paddr.val = (paddr.val / 2 ^ (i + 1)) * 2 ^ (i + 1) :=
            (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
          rw [this, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
          omega
        simp [this]
      rw [hp0, Bool.false_and]
    · by_cases hi64 : i < 64
      · have h1b : (2 ^ 64 - 2 ^ (psA sz).val).testBit i = true := by
          have hsub : 2 ^ 64 - 2 ^ (psA sz).val = (2 ^ (64 - (psA sz).val) - 1) * 2 ^ (psA sz).val := by
            rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          rw [hsub, Nat.testBit_mul_two_pow, decide_eq_true (by omega), Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
        rw [h1b, Bool.and_true]
      · have hp0 : paddr.val.testBit i = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le paddr.bv.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [hp0, Bool.false_and]
  have hrt : vmRightsOfA vm = s2RightsE e := by
    unfold s2RightsE
    rw [hapE]
    rcases hvm with rfl | rfl
    · simp [vmRW_litA, vmRightsOfA]
    · have hne : capability.VM_READ_ONLY ≠ capability.VM_READ_WRITE := by
        unfold capability.VM_READ_ONLY capability.VM_READ_WRITE; decide
      simp [hne, vmRO_litA, vmRightsOfA]
  refine ⟨hne0, ?_, ?_⟩
  · unfold makeUserPte
    refine ⟨hb0, ?_, hbase, by rw [hd]; exact hpa⟩
    rw [hb1, hpg, decide_eq_true_iff]
  · unfold makeUserPte
    have hExec : VMAttribute.execute ∈ attribsFromWord attr.bv ↔ attr.bv.getLsbD 2 = false := by
      simp [attribsFromWord, Fl4SpecA64.testBit]
    have hDev : VMAttribute.device ∈ attribsFromWord attr.bv ↔ attr.bv.getLsbD 0 = false := by
      simp [attribsFromWord, Fl4SpecA64.testBit]
    refine ⟨hsm, hrt, ?_, ?_, ?_⟩
    · rw [h54E]
      by_cases hR : Rights.allowRead ∈ R
      · have hcr1 : cr = true := by rw [hcr]; exact decide_eq_true hR
        rw [hcr1]; simp [hR, hExec]
      · have hcr0 : cr = false := by rw [hcr]; exact decide_eq_false hR
        rw [hcr0]; simp [hR]
    · rw [hmaE]
      have hmem : VMAttribute.device ∈ (attribsFromWord attr.bv \ {VMAttribute.global}) \
          (if Rights.allowRead ∉ R then {VMAttribute.execute} else ∅) ↔
          VMAttribute.device ∈ attribsFromWord attr.bv := by
        by_cases hr : Rights.allowRead ∉ R <;> simp [hr]
      rw [hmem, hDev]
      cases attr.bv.getLsbD 0 <;> simp
    · simp

end s2Leaf

/-! ## Table/root updates, walks and installs -/

section extMap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Pp Tb X Y T2 : Set U64} {Lv : U64 → Nat} {Sh2 : U64 → Nat} {s : S} {σ : State Unit}

theorem ExtVsRelA.of_ptWriteMapE {mem mem' : U64 → U64} {word : U64} {pte : PTE}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) {t0 i0 : U64} (ht0 : t0 ∈ T2) (hi0 : i0.val < 512)
    (hpte : DescRelE (G2E T2 Sh2) (Sh2 t0) word pte ∧ S2AttrE (Sh2 t0) word pte)
    (hm : ∀ b, Aligned b → mem' b = if peAF t0 i0 = b then word else mem b)
    (hch : ∀ ppn, pte = .pageTablePTE ppn → dTabA word ≠ t0 ∧
      ∀ j : U64, j.val < 512 → dBitA (mem (peAF (dTabA word) j)) 0 = false ∧
        ∀ pt1, σ.kheap (specPtr (dTabA word)) = some (.archObj (.pageTable pt1)) →
          Fl4SpecA64.ptApply pt1 j.bv = .invalidPTE) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ (.pt (specPtr (peAF t0 i0))) pte) := by
  have ha0 := E.tal t0 ht0
  have ha0' : t0.val % 4096 = 0 := Nat.mod_eq_zero_of_dvd ha0
  obtain ⟨pt0, hk0, hty0, he0⟩ := E.s2pt t0 ht0
  rw [extPtSetE hk0 ha0' hi0]
  have hko : ∀ q, q ≠ t0 → (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv pte)).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => by rw [ptSetA_kheap, if_neg (fun e => hq (specPtr_inj e))]
  have hw : ∀ b, ExtFootE X Y T2 b → b ≠ peAF t0 i0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (E.foot_alignedE hY b hb), if_neg (Ne.symm hne)]
  have hActS2 : ∀ {r}, ActiveS2RootA Pp X (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv pte)) r →
      ActiveS2RootA Pp X σ r := fun ha =>
    ha.of_spec (σ' := ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv pte)) rfl
      fun p hp => hko p (fun e => (E.pgd t0 (Or.inl ht0)).1 (e ▸ Or.inl hp))
  have hReachBack : ∀ {q},
      S2ReachA Pp X T2 Sh2 mem' (ptSetA σ (specPtr t0) (Fl4SpecA64.ptUpd pt0 i0.bv pte)) q →
      S2ReachA Pp X T2 Sh2 mem σ q ∨ (∃ ppn, pte = .pageTablePTE ppn ∧ q = dTabA word) := by
    intro q hq
    induction hq with
    | root ha => exact Or.inl (.root (hActS2 ha))
    | @stepRoot r i ha hi h3 ht2 =>
      have ha' := hActS2 ha
      have hi1k : i.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      obtain ⟨n1, n2⟩ := E.t2x t0 ht0 r ha'.1
      rw [hw _ (rootFootE ha'.1 (E.xal r ha'.1) hi1k)
        (Ne.symm (rootNeE (E.xal r ha'.1) hi1k ha0 hi0 n1 n2))] at h3 ht2 ⊢
      exact Or.inl (.stepRoot ha' hi h3 ht2)
    | @stepPt t i _ ht h12 hi h3 ht2 ih =>
      rcases ih with hpar | ⟨ppn, hpte', rfl⟩
      · by_cases heq : peAF t i = peAF t0 i0
        · obtain ⟨rfl, rfl⟩ := peAF_injA (Nat.mod_eq_zero_of_dvd (E.tal t ht)) ha0' hi hi0 heq
          rw [hm _ (peAF_alignedA ha0' hi), if_pos rfl] at h3 ht2 ⊢
          obtain ⟨hb0, hb1⟩ := (and3_bitsA word).1 h3
          cases pte with
          | invalidPTE => exact absurd (hpte.1.symm.trans hb0) Bool.false_ne_true
          | pageTablePTE ppn => exact Or.inr ⟨ppn, rfl, rfl⟩
          | pagePTE _ _ _ _ =>
            have := hpte.1.2.1.1 hb1; omega
        · rw [hw _ (.s2pt t i ht hi) heq] at h3 ht2 ⊢
          exact Or.inl (.stepPt hpar ht h12 hi h3 ht2)
      · subst hpte'
        obtain ⟨hdne, hinv⟩ := hch ppn rfl
        have hdT2 : dTabA word ∈ T2 := hpte.1.2.2.2.2.2.1
        have heqN : peAF (dTabA word) i ≠ peAF t0 i0 := pgNeE (E.tal _ hdT2) ha0 hi hi0 hdne
        rw [hw _ (.s2pt (dTabA word) i hdT2 hi) heqN] at h3
        obtain ⟨hb0, -⟩ := (and3_bitsA _).1 h3
        exact absurd ((hinv i hi).1.symm.trans hb0) Bool.false_ne_true
  refine ⟨?_, ?_, E.tsh, ?_, ?_, E.xal, E.tal, E.pgd, E.t2x, E.ypg, E.ypp⟩
  · intro r hr
    obtain ⟨es, hk, he⟩ := E.s2root r hr
    obtain ⟨n1, n2⟩ := E.t2x t0 ht0 r hr
    refine ⟨es, by rw [hko r (Ne.symm n1)]; exact hk, fun ha i hi hmi => ?_⟩
    rw [hw _ (rootFootE hr (E.xal r hr) hi) (Ne.symm (rootNeE (E.xal r hr) hi ha0 hi0 n1 n2))]
    exact he (hActS2 ha) i hi hmi
  · intro t ht
    by_cases htt : t = t0
    · subst htt
      refine ⟨Fl4SpecA64.ptUpd pt0 i0.bv pte, by rw [ptSetA_kheap, if_pos rfl], by rw [ptUpd_typeA]; exact hty0,
        fun hr j hj => ?_⟩
      rw [ptApply_updA pt0 hi0 hj]
      by_cases hji : j = i0
      · subst hji
        rw [if_pos rfl, hm _ (peAF_alignedA ha0' hj), if_pos rfl]
        exact hpte
      · rw [if_neg hji, hw _ (.s2pt t j ht hj) (fun e => hji (peAF_injA ha0' ha0' hj hi0 e).2)]
        rcases hReachBack hr with hpar | ⟨ppn, hpte', hdw⟩
        · exact he0 hpar j hj
        · exact absurd hdw.symm (hch ppn hpte').1
    · obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
      refine ⟨pt, by rw [hko t htt]; exact hk, hty, fun hr j hj => ?_⟩
      rw [hw _ (.s2pt t j ht hj) (pgNeE (E.tal t ht) ha0 hj hi0 htt)]
      rcases hReachBack hr with hpar | ⟨ppn, hpte', rfl⟩
      · exact he hpar j hj
      · obtain ⟨-, hinv⟩ := hch ppn hpte'
        rw [(hinv j hj).2 pt hk]
        exact ⟨(hinv j hj).1, trivial⟩
  · intro y hy
    have hne : y ≠ t0 := fun e => (E.pgd t0 (Or.inl ht0)).2 (e ▸ hy)
    rw [hw _ (.wl0 y hy) (pgNeE (al4kE (hY y hy)) ha0 (by decide) hi0 hne)]
    exact E.wl0 y hy
  · intro y hy i hi
    have hne : y ≠ t0 := fun e => (E.pgd t0 (Or.inl ht0)).2 (e ▸ hy)
    rw [hw _ (.wlo y i hy hi) (pgNeE (al4kE (hY y hy)) ha0 (by omega) hi0 hne)]
    exact E.wlo y hy i hi

theorem ExtVsRelA.of_rootWriteMapE {mem mem' : U64 → U64} {word : U64} {pte : PTE}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ)
    (hY : ∀ y ∈ Y, 8192 ∣ y.val) {r0 j0 : U64} (hr0 : r0 ∈ X) (hj0 : j0.val < 1024)
    (hpte : DescRelE (G2E T2 Sh2) s2Geom.topShift word pte ∧ S2AttrE s2Geom.topShift word pte)
    (hm : ∀ b, Aligned b → mem' b = if peAF r0 j0 = b then word else mem b)
    (hch : ∀ ppn, pte = .pageTablePTE ppn →
      ∀ j : U64, j.val < 512 → dBitA (mem (peAF (dTabA word) j)) 0 = false ∧
        ∀ pt1, σ.kheap (specPtr (dTabA word)) = some (.archObj (.pageTable pt1)) →
          Fl4SpecA64.ptApply pt1 j.bv = .invalidPTE) :
    ExtVsRelA Pp Tb X Y T2 Sh2 mem' (extSlotWriteX σ (.root (specPtr r0) j0.val) pte) := by
  have ha0 := E.xal r0 hr0
  obtain ⟨es0, hk0, he0⟩ := E.s2root r0 hr0
  have hk1 := extRootSetE hk0 j0.val pte
  have hko : ∀ q, q ≠ r0 → (extSlotWriteX σ (.root (specPtr r0) j0.val) pte).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => kheap_writeX (fun e => hq (specPtr_inj e))
  have hw : ∀ b, ExtFootE X Y T2 b → b ≠ peAF r0 j0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (E.foot_alignedE hY b hb), if_neg (Ne.symm hne)]
  have hActS2 : ∀ {r}, ActiveS2RootA Pp X (extSlotWriteX σ (.root (specPtr r0) j0.val) pte) r →
      ActiveS2RootA Pp X σ r := fun ha =>
    ha.of_spec (σ' := extSlotWriteX σ (.root (specPtr r0) j0.val) pte) rfl
      fun p hp => hko p (fun e => (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).1 (e ▸ Or.inl hp))
  have hReachBack : ∀ {q},
      S2ReachA Pp X T2 Sh2 mem' (extSlotWriteX σ (.root (specPtr r0) j0.val) pte) q →
      S2ReachA Pp X T2 Sh2 mem σ q ∨ (∃ ppn, pte = .pageTablePTE ppn ∧ q = dTabA word) := by
    intro q hq
    induction hq with
    | root ha => exact Or.inl (.root (hActS2 ha))
    | @stepRoot r i ha hi h3 ht2 =>
      have ha' := hActS2 ha
      have hi1k : i.val < 1024 := by have := s2GeomNumE.2.2.1; omega
      by_cases heq : peAF r i = peAF r0 j0
      · by_cases hrr : r = r0
        · subst hrr
          have hij := peAF_1kInjE ha0 hi1k hj0 heq
          subst hij
          rw [hm _ (E.foot_alignedE hY _ (rootFootE hr0 ha0 hj0)), if_pos rfl] at h3 ht2 ⊢
          obtain ⟨hb0, hb1⟩ := (and3_bitsA word).1 h3
          cases pte with
          | invalidPTE => exact absurd (hpte.1.symm.trans hb0) Bool.false_ne_true
          | pageTablePTE ppn => exact Or.inr ⟨ppn, rfl, rfl⟩
          | pagePTE _ _ _ _ =>
            have h12 : s2Geom.topShift = 12 := hpte.1.2.1.1 hb1
            rcases s2GeomNumE.1 with h | h <;> omega
        · exact absurd heq (peAF_rootNeE (E.xal r ha'.1) ha0 hi1k hj0 hrr)
      · rw [hw _ (rootFootE ha'.1 (E.xal r ha'.1) hi1k) heq] at h3 ht2 ⊢
        exact Or.inl (.stepRoot ha' hi h3 ht2)
    | @stepPt t i _ ht h12 hi h3 ht2 ih =>
      obtain ⟨n1, n2⟩ := E.t2x t ht r0 hr0
      rw [hw _ (.s2pt t i ht hi) (rootNeE ha0 hj0 (E.tal t ht) hi n1 n2)] at h3 ht2 ⊢
      rcases ih with hpar | ⟨ppn, hpte', rfl⟩
      · exact Or.inl (.stepPt hpar ht h12 hi h3 ht2)
      · obtain ⟨hb0, -⟩ := (and3_bitsA _).1 h3
        exact absurd (((hch ppn hpte' i hi).1).symm.trans hb0) Bool.false_ne_true
  refine ⟨?_, ?_, E.tsh, ?_, ?_, E.xal, E.tal, E.pgd, E.t2x, E.ypg, E.ypp⟩
  · intro r hr
    by_cases hrr : r = r0
    · subst hrr
      refine ⟨_, hk1, fun ha i hi hmi => ?_⟩
      show DescRelE _ _ _ (if i.val = j0.val then pte else es0 ⟨i.val, hi⟩) ∧
        S2AttrE _ _ (if i.val = j0.val then pte else es0 ⟨i.val, hi⟩)
      by_cases hij : i.val = j0.val
      · rw [if_pos hij, hm _ (E.foot_alignedE hY _ (rootFootE hr ha0 hi)),
          if_pos (by rw [UScalar.eq_of_val_eq hij])]
        exact hpte
      · rw [if_neg hij, hw _ (rootFootE hr ha0 hi) (fun e => hij (by rw [peAF_1kInjE ha0 hi hj0 e]))]
        exact he0 (hActS2 ha) i hi hmi
    · obtain ⟨es, hk, he⟩ := E.s2root r hr
      refine ⟨es, by rw [hko r hrr]; exact hk, fun ha i hi hmi => ?_⟩
      rw [hw _ (rootFootE hr (E.xal r hr) hi) (peAF_rootNeE (E.xal r hr) ha0 hi hj0 hrr)]
      exact he (hActS2 ha) i hi hmi
  · intro t ht
    obtain ⟨n1, n2⟩ := E.t2x t ht r0 hr0
    obtain ⟨pt, hk, hty, he⟩ := E.s2pt t ht
    refine ⟨pt, by rw [hko t n1]; exact hk, hty, fun hr j hj => ?_⟩
    rw [hw _ (.s2pt t j ht hj) (rootNeE ha0 hj0 (E.tal t ht) hj n1 n2)]
    rcases hReachBack hr with hpar | ⟨ppn, hpte', rfl⟩
    · exact he hpar j hj
    · have hinv := hch ppn hpte' j hj
      rw [hinv.2 pt hk]
      exact ⟨hinv.1, trivial⟩
  · intro y hy
    have h1 := (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).2
    have h2 := (E.pgd _ (Or.inr ⟨r0, hr0, Or.inr rfl⟩)).2
    rw [hw _ (.wl0 y hy) (rootNeE ha0 hj0 (al4kE (hY y hy)) (by decide) (fun e => h1 (e ▸ hy))
      (fun e => h2 (e ▸ hy)))]
    exact E.wl0 y hy
  · intro y hy i hi
    have h1 := (E.pgd r0 (Or.inr ⟨r0, hr0, Or.inl rfl⟩)).2
    have h2 := (E.pgd _ (Or.inr ⟨r0, hr0, Or.inr rfl⟩)).2
    rw [hw _ (.wlo y i hy hi) (rootNeE ha0 hj0 (al4kE (hY y hy)) (by omega) (fun e => h1 (e ▸ hy))
      (fun e => h2 (e ▸ hy)))]
    exact E.wlo y hy i hi

theorem VsRelA.of_hiRootWriteMapE {mem mem' : U64 → U64} {ksb word : U64} {pte : PTE}
    (R : VsRelA Pp Tb Lv X Y mem ksb σ) (hK : Aligned ksb)
    {y0 j0 : U64} (hy0 : y0 ∈ Y) (hj0 : j0.val < 512) (hA : ¬ AsW ksb (peAF (wa y0 4096#u64) j0))
    (hpte : PteRelA Tb Lv 1 word pte) (hnp : wa y0 4096#u64 ∉ Pp)
    (hm : ∀ b, Aligned b → mem' b = if peAF (wa y0 4096#u64) j0 = b then word else mem b)
    (hch : ∀ ppn, pte = .pageTablePTE ppn →
      ∀ j : U64, j.val < 512 → dBitA (mem (peAF (dTabA word) j)) 0 = false ∧
        ∀ t1, σ.kheap (specPtr (dTabA word)) = some (.archObj (.pageTable t1)) →
          Fl4SpecA64.ptApply t1 j.bv = .invalidPTE) :
    VsRelA Pp Tb Lv X Y mem' ksb (extSlotWriteX σ (.root (specPtr y0) j0.val) pte) := by
  have ha0 : 4096 ∣ (wa y0 4096#u64).val := Nat.dvd_of_mod_eq_zero (waWin_modA (R.yal y0 hy0))
  have ha0' : (wa y0 4096#u64).val % 4096 = 0 := waWin_modA (R.yal y0 hy0)
  obtain ⟨l1, hk0, he0⟩ := R.high y0 hy0
  have hk1 := extRootSetE hk0 j0.val pte
  have hko : ∀ q, q ≠ y0 → (extSlotWriteX σ (.root (specPtr y0) j0.val) pte).kheap (specPtr q) =
      σ.kheap (specPtr q) := fun q hq => kheap_writeX (fun e => hq (specPtr_inj e))
  have hw : ∀ b, VsFootA Pp Tb Y ksb b → b ≠ peAF (wa y0 4096#u64) j0 → mem' b = mem b := fun b hb hne => by
    rw [hm b (R.foot_alignedA hK b hb), if_neg (Ne.symm hne)]
  have hne_asid : ∀ i : U64, i.val < 128 → atAF ksb i ≠ peAF (wa y0 4096#u64) j0 := fun i hi e =>
    hA (e ▸ atAF_asWA hi)
  have hne_pool : ∀ p ∈ Pp, ∀ lo : U64, lo.val < 512 → peAF p lo ≠ peAF (wa y0 4096#u64) j0 := fun p hp lo hlo =>
    pgNeE (R.pal p hp) ha0 hlo hj0 (fun e => hnp (e ▸ hp))
  have hActP : ∀ {p}, ActivePoolA mem' ksb p → ActivePoolA mem ksb p := by
    rintro p ⟨hpne, hi, hh, htab⟩
    rw [hw _ (.asid hi hh) (hne_asid hi hh)] at htab
    exact ⟨hpne, hi, hh, htab⟩
  have hActR : ∀ {asid raw}, ActiveAsidRootA mem' ksb Pp asid raw → ActiveAsidRootA mem ksb Pp asid raw := by
    rintro asid raw ⟨hi, lo, hh, hl, ha', pool, hp, hpne, htab, hword, hrne⟩
    rw [hw _ (.asid hi hh) (hne_asid hi hh)] at htab
    rw [hw _ (.pool pool lo hp hl) (hne_pool pool hp lo hl)] at hword
    exact ⟨hi, lo, hh, hl, ha', pool, hp, hpne, htab, hword, hrne⟩
  have hActH : ∀ {y}, ActiveHighRootA mem' ksb Pp y → ActiveHighRootA mem ksb Pp y := by
    rintro y ⟨asid, raw, ha, htag, hy⟩
    exact ⟨asid, raw, hActR ha, htag, hy⟩
  have hPathBack : ∀ {tag sh q}, VsPathA Pp Tb Y mem' ksb tag sh q →
      VsPathA Pp Tb Y mem ksb tag sh q ∨ (∃ ppn, pte = .pageTablePTE ppn ∧ q = dTabA word) := by
    intro tag sh q hpth
    induction hpth with
    | native ha htag htb => exact Or.inl (.native (hActR ha) htag htb)
    | high ha htag hy => exact Or.inl (.high (hActR ha) htag hy)
    | @child tag tb j sh _ htY h12 hj h3' ih =>
      rcases ih with hpar | ⟨ppn, hpte', rfl⟩
      · by_cases heq : peAF tb j = peAF (wa y0 4096#u64) j0
        · rcases htY with htb | ⟨y, hy, rfl⟩
          · exact absurd heq (pgNeE (R.al tb htb) ha0 hj hj0 (fun e => R.ytb y0 hy0 (e ▸ htb)))
          · rw [heq, hm _ (peAF_alignedA ha0' hj0), if_pos rfl] at h3' ⊢
            obtain ⟨hb0, hb1⟩ := (and3_bitsA word).1 h3'
            cases pte with
            | invalidPTE => exact absurd (hpte.symm.trans hb0) Bool.false_ne_true
            | pageTablePTE ppn => exact Or.inr ⟨ppn, rfl, rfl⟩
            | pagePTE _ _ _ _ =>
              have := hpte.2.2.2.1.1 hb1; omega
        · have hmemEq : mem' (peAF tb j) = mem (peAF tb j) := by
            rcases htY with htb | ⟨y, hy, rfl⟩
            · exact hw _ (.pt tb j htb hj) heq
            · exact hw _ (.high y j hy hj) heq
          rw [hmemEq] at h3' ⊢
          exact Or.inl (.child hpar htY h12 hj h3')
      · subst hpte'
        have hdTb : dTabA word ∈ Tb := hpte.2.2.2.2.2.1
        have heqN : peAF (dTabA word) j ≠ peAF (wa y0 4096#u64) j0 :=
          pgNeE (R.al _ hdTb) ha0 hj hj0 (fun e => R.ytb y0 hy0 (e ▸ hdTb))
        rw [hw _ (.pt (dTabA word) j hdTb hj) heqN] at h3'
        obtain ⟨hb0, -⟩ := (and3_bitsA _).1 h3'
        exact absurd ((hch ppn rfl j hj).1.symm.trans hb0) Bool.false_ne_true
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, R.lv, R.al, R.pal, R.yal, R.ytb⟩
  · intro i hi
    rw [show (extSlotWriteX σ (.root (specPtr y0) j0.val) pte).archState = σ.archState from rfl]
    rw [hw _ (.asid i hi) (hne_asid i hi)]
    exact R.table i hi
  · intro i hi
    rw [hw _ (.asid i hi) (hne_asid i hi)]
    exact R.tmem i hi
  · intro p hp
    obtain ⟨f, hkf, hf⟩ := R.pool p hp
    have hne : p ≠ y0 := fun e => by subst e; rw [hk0] at hkf; cases hkf
    refine ⟨f, by rw [hko p hne]; exact hkf, fun ha lo hlo => ?_⟩
    rw [hw _ (.pool p lo hp hlo) (hne_pool p hp lo hlo)]
    exact hf (hActP ha) lo hlo
  · intro p hp ha lo hlo
    rw [hw _ (.pool p lo hp hlo) (hne_pool p hp lo hlo)]
    exact R.kind p hp (hActP ha) lo hlo
  · intro h0
    have h0' : mem (atAF ksb 0#u64) ≠ 0#u64 := by
      rwa [hw _ (.asid 0#u64 (by decide)) (hne_asid 0#u64 (by decide))] at h0
    have hp0 := R.tmem 0#u64 (by decide) h0'
    rw [hw _ (.asid 0#u64 (by decide)) (hne_asid 0#u64 (by decide)),
      hw _ (.pool _ 0#u64 hp0 (by decide)) (hne_pool _ hp0 0#u64 (by decide))]
    exact R.asid0 h0'
  · intro t ht
    obtain ⟨pt, hkt, hty, he⟩ := R.pt t ht
    have hne : t ≠ y0 := fun e => by subst e; rw [hk0] at hkt; cases hkt
    have hne2 : t ≠ wa y0 4096#u64 := fun e => R.ytb y0 hy0 (e ▸ ht)
    refine ⟨pt, by rw [hko t hne]; exact hkt, hty, fun hr i hi => ?_⟩
    rw [hw _ (.pt t i ht hi) (pgNeE (R.al t ht) ha0 hi hj0 hne2)]
    obtain ⟨tag, sh, htag, hpth⟩ := hr
    rcases hPathBack hpth with hpar | ⟨ppn, hpte', rfl⟩
    · exact he ⟨tag, sh, htag, hpar⟩ i hi
    · have hinv := hch ppn hpte' i hi
      rw [hinv.2 pt hkt]
      exact hinv.1
  · intro y hy
    by_cases hyy : y = y0
    · subst hyy
      refine ⟨_, hk1, fun ha i hi => ?_⟩
      show PteRelA Tb Lv 1 _ (if i.val = j0.val then pte else l1 ⟨i.val, hi⟩)
      by_cases hij : i.val = j0.val
      · rw [if_pos hij, hm _ (peAF_alignedA ha0' hi), if_pos (by rw [UScalar.eq_of_val_eq hij])]
        exact hpte
      · rw [if_neg hij, hw _ (.high y i hy hi) (fun e => hij (congrArg UScalar.val (peAF_injA ha0' ha0' hi hj0 e).2))]
        exact he0 (hActH ha) i hi
    · obtain ⟨l1', hk', he'⟩ := R.high y hy
      have hne : wa y 4096#u64 ≠ wa y0 4096#u64 := fun e => hyy (by
        have h1 := congrArg UScalar.val e
        have hy1 := al8kE (R.yal y hy)
        have hy2 := al8kE (R.yal y0 hy0)
        rw [wa_val, wa_val, show (4096#u64 : U64).val = 4096 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact UScalar.eq_of_val_eq (by omega))
      refine ⟨l1', by rw [hko y hyy]; exact hk', fun ha i hi => ?_⟩
      rw [hw _ (.high y i hy hi) (pgNeE (Nat.dvd_of_mod_eq_zero (waWin_modA (R.yal y hy))) ha0 hi hj0 hne)]
      exact he' (hActH ha) i hi

theorem VsRelA.of_ptWriteMapE {mem mem' : U64 → U64} {ksb word : U64} {pte : PTE}
    (R : VsRelA Pp Tb Lv X Y mem ksb σ) (hK : Aligned ksb)
    {t0 i0 : U64} (ht0 : t0 ∈ Tb) (_h1 : 1 ≤ Lv t0) (hi0 : i0.val < 512) (hA : ¬ AsW ksb (peAF t0 i0))
    (hpte : PteRelA Tb Lv (Lv t0) word pte)
    (hm : ∀ b, Aligned b → mem' b = if peAF t0 i0 = b then word else mem b)
    (hch : ∀ ppn, pte = .pageTablePTE ppn → dTabA word ≠ t0 ∧
      ∀ j : U64, j.val < 512 → dBitA (mem (peAF (dTabA word) j)) 0 = false ∧
        ∀ t1, σ.kheap (specPtr (dTabA word)) = some (.archObj (.pageTable t1)) →
          Fl4SpecA64.ptApply t1 j.bv = .invalidPTE) :
    VsRelA Pp Tb Lv X Y mem' ksb (extSlotWriteX σ (.pt (specPtr (peAF t0 i0))) pte) := by
  have ha0' : t0.val % 4096 = 0 := R.al_mod ht0
  obtain ⟨pt0, hk0, -, -⟩ := R.pt t0 ht0
  rw [extPtSetE hk0 ha0' hi0]
  exact R.of_storePteA ht0 hi0 hk0 hpte hA
    (fun b hb hne => by rw [hm b (R.foot_alignedA hK b hb), if_neg (Ne.symm hne)])
    (by rw [hm _ (peAF_alignedA ha0' hi0), if_pos rfl]) hch

set_option maxHeartbeats 1000000 in
theorem ept_lookup_slot_mapA
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {p n : U64} (hp : p ∈ X)
    (hact : ActiveS2RootA Pp X σ p)
    (hn : n.val = fl4A64Platform.s2IpaBits) (va : U64) :
    ept.lookup_slot st s p va n ⦃ lu =>
      let pos := extLookupSlot σ s2Geom (specPtr p) va.bv
      lu.shift.val = pos.shift ∧
        SlotRelE (G2ReachE Pp X T2 Sh2 (L.mem s) σ) (TopS2ReachE Pp X σ) lu.slot pos.slot pos.shift ⦄ := by
  let pos := extLookupSlot σ s2Geom (specPtr p) va.bv
  obtain ⟨g, kk, hg, hkk, hmk, h64, hts, hrem, htop⟩ := s2StartE hn
  obtain ⟨hj, hsl⟩ := htop va p
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) E.goodE (topOkS2E E)
    va pos False 0#u64 (fun h => h.elim) g.top_shift (peAF p (idxME va g.top_shift kk))
    (core.num.U64.wrapping_sub g.levels 1#u64)
    (Or.inl ⟨extTopPos s2Geom (specPtr p) va.bv, by rw [hrem]; rfl, hts.symm,
      Or.inr ⟨p, _, hp, hact, hj, rfl, hsl, rfl⟩⟩))
  unfold ept.lookup_slot
  rw [hg, bind_ok, ept_entry_addrE _ _ _ _ h64 hmk, bind_ok]
  simp only [lift, bind_ok]
  rw [ept_lookup_loopE, hlu, bind_ok]
  exact (WP.spec_ok _).2 ⟨hpost.1.symm, hpost.2⟩

set_option maxHeartbeats 1000000 in
theorem lookup_pt_slot_hiA
    (R : VsRelA Pp Tb Lv X Y (L.mem s) (L.ksb s) σ)
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 (L.mem s) σ) {y va : U64} (hy : y ∈ Y)
    (hact : ActiveHighRootA (L.mem s) (L.ksb s) Pp y)
    (hhi : idxA va 39#u64 = 511#u64) :
    vspace.lookup_pt_slot st s y va ⦃ lu =>
      let pos := extLookupSlot σ highGeom (specPtr y) va.bv
      lu.shift.val = pos.shift ∧
        SlotRelE (G1ReachE Pp Tb Y Lv (L.mem s) (L.ksb s)) (TopHiReachE Pp Y (L.mem s) (L.ksb s))
          lu.slot pos.slot pos.shift ⦄ := by
  obtain ⟨hb0, hb1, htab⟩ := E.wl0 _ hy
  have hP0 : True → (L.mem s (peAF y (idxA va 39#u64)) &&& 3#u64) = 3#u64 ∧
      ∀ s1 l1 : U64, s1.val = 30 → l1.val = 2 →
        WkE (G1ReachE Pp Tb Y Lv (L.mem s) (L.ksb s)) (TopHiReachE Pp Y (L.mem s) (L.ksb s)) σ va
          (extLookupSlot σ highGeom (specPtr y) va.bv)
          (s1, peAF (dTabA (L.mem s (peAF y (idxA va 39#u64)))) (idxA va s1), l1) := fun _ => by
    rw [hhi]
    refine ⟨(and3_bitsA _).2 ⟨hb0, hb1⟩, fun s1 l1 hs1 hl1 => ⟨extTopPos highGeom
      (specPtr y) va.bv, by rw [hl1]; rfl, hs1.symm, Or.inr ⟨y, idxA va s1, hy, hact, idxA_lt _ _,
        by rw [htab], ?_, rfl⟩⟩⟩
    show ExtSlot.root _ ((va.bv.toNat >>> 30) % (511 + 1)) = _
    rw [idxA_val, hs1, Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨⟨lsh, lsl⟩, hlu, hpost⟩ := spec_ex_fd (lookup_loopE (st := st) R.goodE (topOkHiE R) va _ True _ hP0
    39#u64 _ 3#u64 (Or.inr ⟨trivial, rfl⟩))
  unfold vspace.lookup_pt_slot
  rw [show vspace.TOP_LEVEL_SHIFT = 39#u64 by unfold vspace.TOP_LEVEL_SHIFT; rfl, entry_addr_eqA _ _ _ (by simp),
    bind_ok, hlu, bind_ok]
  exact (WP.spec_ok _).2 ⟨hpost.1.symm, hpost.2⟩

abbrev ExtWordWriteA (s s' : S) (slot word : U64) : Prop :=
  L.ksb s' = L.ksb s ∧ L.cpu s' = L.cpu s ∧
    ∀ b, Aligned b → L.mem s' b = if slot = b then word else L.mem s b

theorem extWordWriteA {slot word : U64} (hal : Aligned slot) :
    ExtWordWriteA (st := st) s (L.wr s slot word) slot word :=
  ⟨L.ksb_wr _ _ _, L.cpu_wr _ _ _, fun _ hb => L.mem_wr _ _ _ _ hal hb⟩

theorem extWordWrite_overA {slot word old : U64} (hal : Aligned slot) :
    ExtWordWriteA (st := st) s (L.wr (L.wr s slot old) slot word) slot word := by
  refine ⟨by simp only [LawfulStore.ksb_wr], by simp only [LawfulStore.cpu_wr], fun b hb => ?_⟩
  rw [L.mem_wr _ _ _ _ hal hb]
  by_cases h : slot = b
  · simp [h]
  · rw [if_neg h, L.mem_wr _ _ _ _ hal hb, if_neg h, if_neg h]

set_option maxHeartbeats 1000000 in
theorem install_s2_leaf_mapA {A : Type} {ar : machine.Arch A} {AR : A → HwRootA → Prop}
    (K : ArchKeepsA ar AR) {a : A} {hw : HwRootA} (hAR : AR a hw)
    (lu : ept.S2Slot) (word root asid ipa ptr attr : U64) (dev : Bool) (hal : Aligned lu.slot) :
    ept.install_s2_leaf st ar s a lu word root asid ipa ptr dev attr ⦃ r =>
      ExtWordWriteA (st := st) s r.1 lu.slot word ∧ AR r.2 hw ⦄ := by
  have cache (a0 : A) (ha : AR a0 hw) :
      (if (word != 0#u64) = true then
        if dev = true then ok a0
        else
          if (attr &&& fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE) = 0#u64 then do
            let bytes ← 1#u64 <<< (lu.shift &&& 63#u64)
            let pa ← layout.paddr ptr
            ar.cache_op a0 vspace.CACHE_CLEAN_INVALIDATE 0#u64 asid ipa bytes pa
          else ok a0
      else ok a0) ⦃ a1 => AR a1 hw ⦄ := by
    split <;> try exact (WP.spec_ok _).2 ha
    split <;> try exact (WP.spec_ok _).2 ha
    split <;> try exact (WP.spec_ok _).2 ha
    have hsh : (lu.shift &&& 63#u64).val < 64 := by
      rw [and_maskA lu.shift 6 _ rfl]
      exact Nat.mod_lt _ (by norm_num)
    rw [CapRt.shl_u64_eq _ _ hsh, bind_ok]
    rw [show layout.paddr ptr = ok (core.num.U64.wrapping_sub ptr layout.PPTR_BASE) from rfl, bind_ok]
    exact K.cacheOp a0 hw _ _ _ _ _ _ ha
  have invalidate a0 (ha : AR a0 hw) :
      ar.invalidate_stage2_page a0 asid ipa ⦃ a1 => AR a1 hw ⦄ :=
    K.invS2Page a0 hw asid ipa ha
  unfold ept.install_s2_leaf
  rw [L.read_eq, bind_ok, ept_is_leafE, is_pageE, bind_ok]
  generalize isPgE (L.mem s lu.slot) lu.shift.val = isPg
  cases isPg
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    refine WP.spec_bind (cache a hAR) fun a1 ha1 => ?_
    rw [L.write_eq, bind_ok]
    exact (WP.spec_ok _).2 ⟨extWordWriteA hal, ha1⟩
  · simp only [↓reduceIte, lift, bind_ok, eq_of_spec_fd Fl4ProofsA64.P0.Consts.ept.S2_BBM_MASK.spec]
    split <;> rename_i hne
    · split
      · rw [L.write_eq, bind_ok]
        exact WP.spec_bind (invalidate a hAR) fun a1 ha1 => (WP.spec_ok _).2 ⟨extWordWriteA hal, ha1⟩
      · rw [L.write_eq, bind_ok]
        refine WP.spec_bind (invalidate a hAR) fun a1 ha1 => ?_
        have hc := cache a1 ha1; rw [if_pos hne] at hc
        refine WP.spec_bind hc fun a2 ha2 => ?_
        rw [L.write_eq, bind_ok]
        exact (WP.spec_ok _).2 ⟨extWordWrite_overA hal, ha2⟩
    · rw [L.write_eq, bind_ok]
      refine WP.spec_bind (invalidate a hAR) fun a1 ha1 => ?_
      rw [bind_ok, L.write_eq, bind_ok]
      exact (WP.spec_ok _).2 ⟨extWordWrite_overA hal, ha1⟩

set_option maxHeartbeats 1000000 in
theorem install_page_hiA {A : Type} {ar : machine.Arch A} {AR : A → HwRootA → Prop}
    (K : ArchKeepsA ar AR) {a : A} {hw : HwRootA} (hAR : AR a hw)
    (lu : vspace.PtSlot) (word root asid vaddr attr : U64) (f : vspace.FrameCap) (hal : Aligned lu.slot) :
    vspace.install_page st ar s a lu word root asid vaddr f attr true ⦃ r =>
      ExtWordWriteA (st := st) s r.1 lu.slot word ∧ AR r.2 hw ⦄ := by
  have cache (a0 : A) (ha : AR a0 hw) :
      (if f.is_device = true then ok a0
       else
         if (attr &&& fl4_abi.consts.arm_vm_attr.PAGE_CACHEABLE) = 0#u64 then do
           let bytes ← 1#u64 <<< (lu.shift &&& 63#u64)
           let pa ← layout.paddr f.ptr
           ar.cache_op a0 vspace.CACHE_CLEAN_INVALIDATE root asid vaddr bytes pa
         else ok a0) ⦃ a1 => AR a1 hw ⦄ := by
    split <;> try exact (WP.spec_ok _).2 ha
    split <;> try exact (WP.spec_ok _).2 ha
    have hsh : (lu.shift &&& 63#u64).val < 64 := by
      rw [and_maskA lu.shift 6 _ rfl]
      exact Nat.mod_lt _ (by norm_num)
    rw [CapRt.shl_u64_eq _ _ hsh, bind_ok]
    rw [show layout.paddr f.ptr = ok (core.num.U64.wrapping_sub f.ptr layout.PPTR_BASE) from rfl, bind_ok]
    exact K.cacheOp a0 hw _ _ _ _ _ _ ha
  unfold vspace.install_page vspace.invalidate_mapping
  rw [L.read_eq, bind_ok, is_page_eqA, bind_ok]
  generalize (if lu.shift = 12#u64 then decide ((L.mem s lu.slot &&& 3#u64) = 3#u64)
    else decide ((L.mem s lu.slot &&& 3#u64) = 1#u64)) = isPg
  cases isPg
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    refine WP.spec_bind (cache a hAR) fun a1 ha1 => ?_
    rw [L.write_eq, bind_ok]
    exact (WP.spec_ok _).2 ⟨extWordWriteA hal, ha1⟩
  · simp only [↓reduceIte, lift, bind_ok, eq_of_spec_fd P0.Consts.vspace.BBM_MASK.spec]
    split
    · rw [L.write_eq, bind_ok]
      exact WP.spec_bind (K.invHiPage a hw vaddr hAR) fun a1 ha1 => (WP.spec_ok _).2 ⟨extWordWriteA hal, ha1⟩
    · rw [L.write_eq, bind_ok]
      refine WP.spec_bind (K.invHiPage a hw vaddr hAR) fun a1 ha1 => ?_
      refine WP.spec_bind (cache a1 ha1) fun a2 ha2 => ?_
      rw [L.write_eq, bind_ok]
      exact (WP.spec_ok _).2 ⟨extWordWrite_overA hal, ha2⟩

end extMap

/-! ## Helpers for `s2Limit`, `HIGH_VSPACE`, `performExtVSpace (.map …)`, `CapRt.EncWf` -/

section helpers

private theorem s2LimitEq_loc {n : U64} (h : n.val = fl4A64Platform.s2IpaBits) :
    ept.ipa_limit n = ok (⟨s2IpaLimit⟩ : U64) := by
  unfold ept.ipa_limit ept.geom s2IpaLimit s2IpaBitsOf
  by_cases h42 : n ≤ 42#u64
  · have h42' : fl4A64Platform.s2IpaBits ≤ 42 := by rw [← h]; exact h42
    rw [if_pos h42, if_pos h42', bind_ok, CapRt.shl_u64_eq 1#u64 40#u64 (by decide), bind_ok]
    rfl
  · have h42' : ¬ fl4A64Platform.s2IpaBits ≤ 42 := fun h' => h42 (show n.val ≤ 42 by rw [h]; exact h')
    rw [if_neg h42, if_neg h42']
    by_cases h44 : n = 44#u64
    · have h44' : fl4A64Platform.s2IpaBits = 44 := by rw [← h, h44]; rfl
      rw [if_pos h44, if_pos h44', bind_ok, CapRt.shl_u64_eq 1#u64 44#u64 (by decide), bind_ok]
      rfl
    · have h44' : fl4A64Platform.s2IpaBits ≠ 44 := fun h' => h44 (UScalar.eq_of_val_eq (by rw [h, h']; rfl))
      rw [if_neg h44, if_neg h44', bind_ok, CapRt.shl_u64_eq 1#u64 48#u64 (by decide), bind_ok]
      rfl

private theorem s2IpaLimit_lt48 : s2IpaLimit.toNat < 2 ^ 48 := by
  unfold s2IpaLimit s2IpaBitsOf
  split_ifs <;> decide

private theorem hi_idx39_eq (va : U64) (hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ va) :
    idxA va 39#u64 = 511#u64 := by
  have h1 : 18446743936270598144 ≤ va.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact hlo
  have h2 : va.val < 2 ^ 64 := va.bv.isLt
  apply UScalar.eq_of_val_eq
  rw [idxA_val]
  show (va.val / 2 ^ 39) % 512 = 511
  omega

private theorem hi_canA (va : U64) (hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ va) : CapRt.Canonical va := by
  have h1 : 18446743936270598144 ≤ va.val := by
    have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE; rfl
    rw [← hb]; exact hlo
  have h2 : va.val < 2 ^ 64 := va.bv.isLt
  right
  intro j hj hj47
  show va.val.testBit j = true
  have hpow : 2 ^ 64 - 2 ^ 47 ≤ va.val := by omega
  have hsub : va.val / 2 ^ j ≥ 2 ^ (64 - j) - 1 := by
    have hle : (2 ^ (64 - j) - 1) * 2 ^ j = 2 ^ 64 - 2 ^ j := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h47 : 2 ^ 47 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj47
    have hge : 2 ^ 64 - 2 ^ j ≤ 2 ^ 64 - 2 ^ 47 := by omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (by omega)
  have hlt : va.val / 2 ^ j < 2 ^ (64 - j) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact h2
  have heq : va.val / 2 ^ j = 2 ^ (64 - j) - 1 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, heq]
  have hpos : 1 ≤ 64 - j := by omega
  have hodd : (2 ^ (64 - j) - 1) % 2 = 1 := by
    rcases Nat.exists_eq_add_of_le' hpos with ⟨k, hk⟩
    rw [hk, Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  simp [hodd]

private theorem frameSize_bits_eqA (sz : capability.FrameSize) :
    capability.FrameSize.bits sz = ok (psA sz) := by
  cases sz <;> rfl

private theorem align_check_eqA (sz : capability.FrameSize) (va : U64) :
    ((va &&& core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< ((psA sz &&& 63#u64).val)⟩ : U64) 1#u64) != 0#u64) =
      decide (va.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) ≠ 0) := by
  have hm : (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< ((psA sz &&& 63#u64).val)⟩ : U64) 1#u64).bv =
      mask (pageBitsForSize (frameSizeOfA sz)) := by cases sz <;> decide
  have hm' : (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< ((psA sz &&& 63#u64).val)⟩ : U64) 1#u64).val =
      (mask (pageBitsForSize (frameSizeOfA sz)) : Word).toNat := congrArg BitVec.toNat hm
  apply Bool.eq_iff_iff.2
  simp only [bne_iff_ne, decide_eq_true_iff]
  constructor <;> intro h e
  · exact h (UScalar.eq_of_val_eq (by rw [UScalar.val_and, hm']; exact congrArg BitVec.toNat e))
  · exact h (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and, ← hm']; exact congrArg UScalar.val e))

private theorem checkVpAlignment_runA (sz : capability.FrameSize) (va : U64) (σ : State Unit) :
    (checkVpAlignment (Z := Unit) (frameSizeOfA sz) va.bv).run σ =
      if va.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) ≠ 0 then
        ({(.error .alignmentError, σ)}, False)
      else ({(.ok (), σ)}, False) := by
  have hiff : isAligned va.bv (pageBitsForSize (frameSizeOfA sz)) ↔
      va.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) = 0 := by
    unfold isAligned
    have hm : (mask (pageBitsForSize (frameSizeOfA sz)) : Word).toNat =
        2 ^ pageBitsForSize (frameSizeOfA sz) - 1 := by
      cases sz <;> decide
    rw [show (va.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) = 0) ↔
        (va.bv.toNat &&& (2 ^ pageBitsForSize (frameSizeOfA sz) - 1) = 0) from by
      constructor
      · intro h; have := congrArg BitVec.toNat h; rwa [BitVec.toNat_and, hm] at this
      · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hm]; exact h]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.dvd_iff_mod_eq_zero]
  unfold checkVpAlignment NonDetE.unlessE
  by_cases h : va.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) ≠ 0
  · have hna : ¬ isAligned va.bv (pageBitsForSize (frameSizeOfA sz)) := fun ha => h (hiff.1 ha)
    rw [if_neg hna, if_pos h]; rfl
  · have ha : isAligned va.bv (pageBitsForSize (frameSizeOfA sz)) := hiff.2 (Classical.not_not.mp h)
    rw [if_pos ha, if_neg h]; rfl

private theorem last_eqA (sz : capability.FrameSize) (va : U64) :
    (core.num.U64.wrapping_add va
      (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< ((psA sz &&& 63#u64).val)⟩ : U64) 1#u64)).bv =
      va.bv + mask (pageBitsForSize (frameSizeOfA sz)) := by
  have hm : (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< ((psA sz &&& 63#u64).val)⟩ : U64) 1#u64).bv =
      mask (pageBitsForSize (frameSizeOfA sz)) := by cases sz <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [show (core.num.U64.wrapping_add va _).bv.toNat = (va.val + _ ) % 2 ^ 64 from rfl, BitVec.toNat_add, ← hm]
  rfl

private theorem performExtMap_memA {σ1 σ2 : State Unit} {cap : ArchCap} {cte : CslotPtr} {pte : PTE}
    {sl : ExtSlot} (hsc : ((), σ2) ∈ (setCap (Z := Unit) (.archObjectCap cap) cte σ1).1)
    (hok : ExtSlotOkX σ2 sl) :
    (.ok ([] : List Data), extSlotWriteX σ2 sl pte) ∈
      ((fl4ArchPerformInvocation (Z := Unit) (.extVSpace (.map cap cte pte sl))).run σ1).1 := by
  apply mem_archExtA
  unfold performExtVSpace
  have hst : (storeExtSlot (Z := Unit) sl pte >>= fun _ => pure ([] : List Data)) σ2 =
      ({([], extSlotWriteX σ2 sl pte)}, False) := by
    rw [nd_bind_oneD (storeExtSlot_runX hok pte)]; rfl
  exact ⟨((), σ2), hsc, by dsimp only; rw [hst]; rfl⟩

private theorem extSlotOk_of_s2SlotA {Pp Tb X Y T2 : Set U64} {Sh2 : U64 → Nat} {mem : U64 → U64} {σ : State Unit}
    (E : ExtVsRelA Pp Tb X Y T2 Sh2 mem σ) {x : U64} {sl : ExtSlot} {sh : Nat}
    (h : SlotRelE (G2E T2 Sh2) (TopS2E X) x sl sh) : ExtSlotOkX σ sl := by
  rcases h with ⟨t, i, ⟨ht, -⟩, hi, rfl, rfl⟩ | ⟨r, j, hr, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := E.s2pt t ht
    cases pt with
    | vsRootPT _ => cases hty
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (Nat.mod_eq_zero_of_dvd (E.tal t ht)) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨es, hk, -⟩ := E.s2root r hr
    exact ⟨.stage2Root es, extObjAt_someX.2 hk⟩

private theorem run_liftME_congrA {α β : Type} {f : α → β} {m1 m2 : SEMonad Unit α} {σ : State Unit}
    (h : m1.run σ = m2.run σ) : (NonDetE.liftME f m1).run σ = (NonDetE.liftME f m2).run σ := by
  unfold NonDetE.liftME
  change (NonDet.bind (m1.run) _ σ) = (NonDet.bind (m2.run) _ σ)
  simp only [NonDet.bind, h]

private theorem extSlotOk_of_hiSlotA {Pp Tb X Y : Set U64} {Lv : U64 → Nat} {mem : U64 → U64} {ksb : U64}
    {σ : State Unit} (R : VsRelA Pp Tb Lv X Y mem ksb σ) {x : U64} {sl : ExtSlot} {sh : Nat}
    (h : SlotRelE (G1E Tb Lv) (TopHiE Y) x sl sh) : ExtSlotOkX σ sl := by
  rcases h with ⟨t, i, ⟨ht, h1, -⟩, hi, rfl, rfl⟩ | ⟨y, j, hy, hj, rfl, rfl, -⟩
  · obtain ⟨pt, hk, hty, -⟩ := R.pt t ht
    have hty' : ptType pt = .normalPtT := by rw [hty]; unfold ptTyA; rw [if_neg (by omega)]
    cases pt with
    | vsRootPT _ => cases hty'
    | normalPT f =>
      obtain ⟨hal, hb, -⟩ := slot_geomA .normalPtT (R.al_mod ht) hi
      exact ⟨hal, f, by rw [hb]; exact hk⟩
  · obtain ⟨l1, hk, -⟩ := R.high y hy
    exact ⟨.highVSpace l1, extObjAt_someX.2 hk⟩

end helpers

/-! ## Stage-2 `ept.map_frame` refinement -/

section s2Map
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- **`ept.map_frame` against `decodeS2PageMapAt`** (module docstring): both unmapped plain frames
(`e = false, mp = false`) and mapped Stage-2 frames (`e = true, mp = true`). -/
theorem s2_map_frame_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (FP : FrPlA sz fp mp asid) (hemp : e = mp)
    (root asid1 ipa vm attr : U64) (hrX : root ∈ Z.X) (hactR : ActiveS2RootA Z.Pp Z.X σ root)
    (ha1 : asid1 ≠ 0#u64) (ha16 : asid1.val < 2 ^ 16)
    (hvmRange : vm = capability.VM_KERNEL_ONLY ∨ vm = capability.VM_READ_ONLY ∨ vm = capability.VM_READ_WRITE)
    {rightsMask : U64}
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeS2PageMapAt (Z := Unit) cte (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va) (specPtr root) (asidOfA asid1) ipa.bv rightsMask.bv attr.bv)).run σ) :
    ept.map_frame st ar s a root asid1 ipa vm attr fp sz rt dev asid va (cslotAddrA cte) ⦃ res =>
      VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨has16, hmz0, hmz1, _⟩, hov⟩, -⟩ := hrel0
  have hcanP : CapRt.Canonical fp := by
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap] at this
    cases e <;> exact this.1
  have h16_of_mp : mp = true → va.val < 2 ^ 48 := by
    intro hmp
    have he1 : e = true := hemp.trans hmp
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap, he1] at this
    exact this.2.2.2
  have hsh63 : (psA sz &&& 63#u64).val < 64 := by cases sz <;> decide
  obtain ⟨nIpa, hnIpa, hnvIpa⟩ := hIpa
  -- Unfold ept.map_frame and decodeS2PageMapAt
  unfold ept.map_frame
  rw [frameSize_bits_eqA, bind_ok, hnIpa, bind_ok]
  simp only [lift, bind_ok]
  rw [CapRt.shl_u64_eq 1#u64 _ hsh63, bind_ok]
  simp only [lift, bind_ok]
  rw [align_check_eqA sz ipa]
  -- Alignment check
  by_cases hal : ipa.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) ≠ 0
  · rw [decide_eq_true hal, if_pos rfl]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .alignmentError, ?_, Or.inl trivial⟩
    rw [hD]; unfold decodeS2PageMapAt
    exact run_liftME_errA (run_bind_errorA (by rw [checkVpAlignment_runA, if_pos hal]) _)
  rw [decide_eq_false hal, if_neg Bool.false_ne_true]
  -- Common tail once ipa < 2^48 and lookup is reached
  have tail (hipa48 : ipa.val < 2 ^ 48)
      (hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s s2Geom (specPtr root) ipa.bv)
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        if vm' = ∅ then
          NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte .invalidPTE pos.slot)
        else
          NonDetE.returnOk (.map (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
            (some (asidOfA asid1, ipa.bv)))) cte
            (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
            pos.slot))).run σ) :
      (do
        let lu ← ept.lookup_slot st s root ipa nIpa
        if lu.shift != psA sz then
          ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false (error.LookupFault.MissingCapability lu.shift))), s, a)
        else do
          let cap_read ← vspace.rights_readable rt
          let i4 ← layout.paddr fp
          let ew ← ept.make_s2_leaf i4 vm cap_read attr (psA sz)
          let ct ← sched.cur_thread st s
          let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
          if ew != 0#u64 then
            if ew != 0#u64 then do
              let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1
                (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64) asid1 ipa)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid1 ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
            else do
              let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1
                (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64) asid1 0#u64)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid1 ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
          else
            if ew != 0#u64 then do
              let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1
                (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64) 0#u64 ipa)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid1 ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)
            else do
              let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1
                (.Frame fp sz rt dev (ew != 0#u64) (ew != 0#u64) 0#u64 0#u64)
              let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid1 ipa fp dev attr
              ok (core.result.Result.Ok (), s3, a1)) ⦃ res => VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
    refine WP.spec_bind (ept_lookup_slot_mapA E.j.1.ext hrX hactR hnvIpa ipa) fun lu ⟨hlsh, hslR⟩ => ?_
    have hsl : SlotRelE (G2E Z.T2 Z.Sh2) (TopS2E Z.X) lu.slot
        (extLookupSlot σ s2Geom (specPtr root) ipa.bv).slot
        (extLookupSlot σ s2Geom (specPtr root) ipa.bv).shift :=
      hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopS2E)
    let pos := extLookupSlot σ s2Geom (specPtr root) ipa.bv
    have hD3 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        if vm' = ∅ then
          NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte .invalidPTE pos.slot)
        else
          NonDetE.returnOk (.map (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
            (some (asidOfA asid1, ipa.bv)))) cte
            (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
            pos.slot))).run σ := by
      rw [hD2]
      exact run_liftME_congrA (run_bind_okA (liftE_runA (m := NonDet.gets _) rfl) _)
    by_cases hsh : lu.shift = psA sz
    swap
    · rw [if_pos (bne_iff_ne.2 hsh)]
      have hne : pos.shift ≠ pageBitsForSize (frameSizeOfA sz) := fun heq =>
        hsh (UScalar.eq_of_val_eq (by rw [hlsh, heq, ← pbfs_eqA]))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false (.missingCapability pos.shift), ?_, ?_⟩
      · rw [hD3]
        exact run_liftME_errA (run_bind_errorA (by
          simp only [NonDetE.unlessE, hne, ↓reduceIte, NonDetE.throwError]; rfl) _)
      · exact Or.inl ⟨rfl, hlsh.symm⟩
    rw [if_neg (by rw [hsh, bne_self_eq_false]; exact Bool.false_ne_true)]
    have hpsEq : pos.shift = pageBitsForSize (frameSizeOfA sz) := by
      rw [← hlsh, hsh, pbfs_eqA]
    rw [rights_readableA, bind_ok,
      show layout.paddr fp = ok (core.num.U64.wrapping_sub fp layout.PPTR_BASE) from rfl, bind_ok]
    -- Helper to finish after restart + set_cap + install_s2_leaf
    have finish (ew : U64) (newC : capability.Cap) (newSC : ArchCap) (pte : PTE)
        (hEnc : CapRt.EncWf newC) (hca : CapRelA newC (.archObjectCap newSC))
        (hnn : newC ≠ .Null) (hUA : UA newC (.Frame fp sz rt dev mp e asid va))
        (hnpt : ∀ x a' v' m', newC ≠ .PageTable x m' a' v')
        (hObj : CapObjOkA Z newC) (hpt : ∀ p a v, newC ≠ .PageTable p true a v)
        (hfe : CapFinEqA newC (.Frame fp sz rt dev mp e asid va))
        (hpte : DescRelE (G2E Z.T2 Z.Sh2) pos.shift ew pte ∧ S2AttrE pos.shift ew pte)
        (hnotPt : ∀ ppn, pte ≠ .pageTablePTE ppn)
        (hInv : D = ({(.ok (.extVSpace (.map newSC cte pte pos.slot)), σ)}, False))
        (hnrt : NoRootKindA newC) :
        (do
          let ct ← sched.cur_thread st s
          let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
          let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1 newC
          let (s3, a1) ← ept.install_s2_leaf st ar s2 a lu ew root asid1 ipa fp dev attr
          ok (core.result.Result.Ok (), s3, a1)) ⦃ res => VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
      rw [cur_thread_ok, bind_ok]
      obtain ⟨x, s2, σ2, _, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hwi2, hJ2, hFr2⟩ :=
        restart_setcapJA E RS cte hab hos hEnc hca (hrt := RootSetA.of_noRoot hnrt)
          (hpt := Or.inl (PtSetA.of_noPt (NoPtKindA.of_ne fun r mp a v => hnpt r a v mp)))
      rw [hst, bind_ok, hsc, bind_ok]
      have hcap0 : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va := by
        rw [← capAtA_eq]; exact hcap
      obtain ⟨J2, T2⟩ := hJ2 hTr hnul hnn (by rw [hcap0]; intro h; cases h) (by rw [hcap0]; exact hUA) hObj
        (PtSrcA.nopt hnpt)
      have hSlotAl : Aligned lu.slot := by
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r, j, hr, hj, hluEq, -, -⟩
        · rw [hluEq]; exact peAF_alignedA (Nat.mod_eq_zero_of_dvd (E.j.1.ext.tal t ht)) hi
        · rw [hluEq]; exact E.j.1.ext.foot_alignedE E.j.1.vs.yal _ (rootFootE hr (E.j.1.ext.xal r hr) (by
            have := s2GeomNumE.2.2.1; omega))
      refine WP.spec_bind (install_s2_leaf_mapA K J2.1.ar lu ew root asid1 ipa fp attr dev hSlotAl) fun r ⟨hW, hAR'⟩ => ?_
      have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_s2SlotA J2.1.ext hsl
      have hPerf := performExtMap_memA (pte := pte) hσ2 hExtOk
      -- Update VsRelA, ExtVsRelA, JAtZAX, TreeA, CarryA
      have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
        FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2)
          E.scAl E.ap.vcAl
      have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
      have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
      have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
      have hT2 : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
      have hJ3 : JAtZAX (L := L) AR Z r.1 r.2 (extSlotWriteX σ2 pos.slot pte) m := by
        rcases hsl with ⟨t, i, ⟨ht, hst'⟩, hi, hluEq, hslEq⟩ | ⟨r0, j0, hr0, hj0, hluEq, hslEq, hshEq⟩
        · rw [hluEq] at hW
          rw [hslEq]
          rw [← hst'] at hpte
          have hE3 := J2.1.ext.of_ptWriteMapE J2.1.vs.yal ht hi hpte hW.2.2 (fun ppn h => absurd h (hnotPt ppn))
          have hV3 := J2.1.vs.of_s2WriteE (mem' := L.mem r.1) J2.1.ext (Or.inl ht) (J2.1.ext.tal t ht) hi
            (hT2 t i hi (Or.inl (Or.inl ht))) hK2 (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)])
            (Or.inl ht) (slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi) pte
          have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inl (Or.inl ht)) hW.1 hW.2.1
            (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm (hne i hi))])
            (Or.inr (Or.inr (Or.inl ht))) (fun p hp =>
              kheap_writeX (by rw [slotObjPtE (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]; exact hp))
            (hshr_oneA (q := t) (i := i) (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
              (fun h => by
                obtain ⟨pt0, hk0, -, -⟩ := J2.1.ext.s2pt t ht
                refine h.notTab_of_rel hE3 rfl ht hi (pt := Fl4SpecA64.ptUpd pt0 i.bv pte) ?_ (fun ppn e => hnotPt ppn ?_)
                · rw [extPtSetE hk0 (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi]; simp [ptSetA, setObjA]
                · rw [ptApply_updA pt0 hi hi, if_pos rfl] at e; exact e)
              (fun h => (s1Entry_offA J2.1.vs (Nat.mod_eq_zero_of_dvd (J2.1.ext.tal t ht)) hi
                (fun m => (J2.1.ext.pgd t (Or.inl ht)).1 (Or.inr (Or.inl m)))
                (fun y hy e => (J2.1.ext.pgd t (Or.inl ht)).1 (Or.inr (Or.inr ⟨y, hy, e⟩))) h).elim))
            (by rw [hW.1]; exact hV3) hE3
          exact hJ'.of_arA hAR'
        · rw [hluEq] at hW
          rw [hslEq]
          rw [hshEq] at hpte
          have hj1k : j0.val < 1024 := by have := s2GeomNumE.2.2.1; omega
          have hE3 := J2.1.ext.of_rootWriteMapE J2.1.vs.yal hr0 hj1k hpte hW.2.2 (fun ppn h => absurd h (hnotPt ppn))
          obtain ⟨q, j', hq, hj', hpeq⟩ := rootWordE (J2.1.ext.xal r0 hr0) hj1k
          have hqa : 4096 ∣ q.val := by
            rcases hq with h | h <;> rw [h]
            · exact al4kE (J2.1.ext.xal r0 hr0)
            · exact al4kHiE (J2.1.ext.xal r0 hr0)
          have hV3 := J2.1.vs.of_s2WriteE (mem' := L.mem r.1) J2.1.ext (Or.inr ⟨r0, hr0, hq⟩) hqa hj'
            (hT2 q j' hj' (Or.inl (Or.inr ⟨r0, hr0, hq⟩))) hK2
            (fun b hb hne => by rw [hW.2.2 b hb, if_neg (by rw [hpeq]; exact Ne.symm hne)])
            (Or.inr ⟨r0, hr0, Or.inl rfl⟩) (sl := .root (specPtr r0) j0.val) rfl pte
          have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inl (Or.inr ⟨r0, hr0, hq⟩)) hW.1 hW.2.1
            (fun w hw hne => by rw [hW.2.2 w hw, if_neg (by rw [hpeq]; exact Ne.symm (hne j' hj'))])
            (Or.inl hr0) (fun p hp => kheap_writeX (sl := .root (specPtr r0) j0.val) (pte := pte) hp)
            (hshr_oneA (q := q) (i := j') (by
                rcases hq with h | h <;> rw [h]
                exacts [Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (J2.1.ext.xal r0 hr0)),
                  waWin_modA (J2.1.ext.xal r0 hr0)] : q.val % 4096 = 0) (fun w hw hne => by rw [hW.2.2 w hw, if_neg (by rw [hpeq]; exact Ne.symm hne)])
              (fun h => by
                obtain ⟨es0, hk0, -⟩ := J2.1.ext.s2root r0 hr0
                refine h.notTab_of_relRoot hE3 hpeq.symm hr0 hj1k hj0 (extRootSetE hk0 j0.val pte) (fun ppn e => hnotPt ppn ?_)
                simpa using e)
              (fun h => (s1Entry_offA J2.1.vs (by
                rcases hq with h | h <;> rw [h]
                exacts [Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4096 ∣ 8192) (J2.1.ext.xal r0 hr0)),
                  waWin_modA (J2.1.ext.xal r0 hr0)] : q.val % 4096 = 0) hj'
                (fun m => (J2.1.ext.pgd q (Or.inr ⟨r0, hr0, hq⟩)).1 (Or.inr (Or.inl m)))
                (fun y hy e => (J2.1.ext.pgd q (Or.inr ⟨r0, hr0, hq⟩)).1 (Or.inr (Or.inr ⟨y, hy, e⟩))) h).elim))
            (by rw [hW.1]; exact hV3) hE3
          exact hJ'.of_arA hAR'
      have hoffOS : ¬ InOS OS lu.slot := by
        have hft : ExtFootE Z.X Z.Y Z.T2 lu.slot := by
          rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨r0, j0, hr0, hj0, hluEq, -, -⟩
          · rw [hluEq]; exact .s2pt t i ht hi
          · rw [hluEq]; exact rootFootE hr0 (E.j.1.ext.xal r0 hr0) (by have := s2GeomNumE.2.2.1; omega)
        exact (E.ap.ext lu.slot hft).1
      have hOSK : OSKeep st OS s2 r.1 :=
        osKeep_tabWriteA E.sys.ent.os hoffOS (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
      have hTree3 : TreeA st OS Z.G.chains Z.G.par r.1 := T2.keepO hOSK
      have hCarry3 : CarryA Z (L.mem s) σ → CarryA Z (L.mem r.1) (extSlotWriteX σ2 pos.slot pte) := by
        have hTy : TyKeepA σ (extSlotWriteX σ2 pos.slot pte) :=
          TyKeepA.trans (setThreadState_tyA σ.curThread .restart σ _ (by rw [hset]; rfl))
            (TyKeepA.trans (setCap_tyA _ cte _ _ hσ2)
              (storeExtSlot_tyA pos.slot pte _ _ (by rw [storeExtSlot_runX hExtOk pte]; rfl)))
        have hFr3 : SlotFrA (L := L) OS (cslotAddrA cte) newC s r.1 := hFr2.keepR hos hOSK
        exact fun C => C.of_slotFrA RS.sub hTr hFr3 rfl rfl (fun _ h => h) (fun _ h => h)
          (fun p a v h => (hpt p a v h).elim) (by rw [hcap]; exact hfe) hTy
      exact (WP.spec_ok _).2 ⟨.extVSpace (.map newSC cte pte pos.slot),
        by rw [hInv]; exact ⟨rfl, not_false⟩, stUpdA σ σ.curThread x .restart, hset,
        extSlotWriteX σ2 pos.slot pte, [], hPerf, Z, rfl, rfl, hJ3, hTree3, hCarry3⟩
    -- Case split on vm = kernelOnly vs ro/rw
    rcases hvmRange with rfl | hvm23
    · rw [make_s2_leaf_zeroA _ _ _ _ _ (by unfold capability.VM_KERNEL_ONLY capability.VM_READ_WRITE; decide)
        (by unfold capability.VM_KERNEL_ONLY capability.VM_READ_ONLY; decide), bind_ok]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hvmEmpty : maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv) = ∅ := by
        rw [← hvmEq]; unfold capability.VM_KERNEL_ONLY vmRightsOfA; rfl
      have hInv : D = ({(.ok (.extVSpace (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none)
          cte .invalidPTE pos.slot)), σ)}, False) := by
        rw [hD3]
        apply run_liftME_okA
        rw [run_bind_okA (by simp only [NonDetE.unlessE, hpsEq, ↓reduceIte]; rfl)]
        rw [if_pos hvmEmpty]; rfl
      exact finish 0#u64 (.Frame fp sz rt dev false false 0#u64 0#u64)
        (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) .invalidPTE
        (by simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by decide, Or.inl (fun _ _ _ => by simp)⟩)
        ⟨⟨hr1, hr3, ⟨by decide, fun _ => rfl, by simp, by simp⟩, hov⟩, rfl⟩
        (by intro h; cases h) (UA.of_shapeA rfl (by simp [isUtA])) (fun _ _ _ _ h => by cases h)
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), fun h _ => (by cases h)⟩
        (fun _ _ _ h => by cases h)
        (⟨by cases e <;> rfl, rfl, rfl, rfl⟩) ⟨descRelE_zero _ _, trivial⟩ (fun _ h => by cases h) hInv
        (by intro r hk; rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
    · refine WP.spec_bind (make_s2_leaf_valA _ _ _ _ _ hvm23.symm) fun ew hew => ?_
      obtain ⟨hne0, hDesc, hAttr⟩ := s2_leaf_relA (G := G2E Z.T2 Z.Sh2) (R := vmRightsOfA rt)
        rfl hvm23.symm hew FP.al FP.pa
      have hvmNE : maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv) ≠ ∅ := by
        rw [← hvmEq]
        intro h
        have hm : Rights.allowRead ∈ (∅ : Set Rights) := by
          rw [← h]
          rcases hvm23 with rfl | rfl <;> simp [vmRO_litA, vmRW_litA, vmRightsOfA, vmReadOnly, vmReadWrite]
        simp at hm
      have hbne : (ew != 0#u64) = true := bne_iff_ne.2 hne0
      simp only [hbne, ↓reduceIte]
      have hInv : D = ({(.ok (.extVSpace (.map (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz)
          dev (some (asidOfA asid1, ipa.bv)))) cte
          (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) (vmRightsOfA vm)
            (vmRightsOfA rt) (frameSizeOfA sz)) pos.slot)), σ)}, False) := by
        rw [hD3]
        apply run_liftME_okA
        rw [run_bind_okA (by simp only [NonDetE.unlessE, hpsEq, ↓reduceIte]; rfl)]
        rw [if_neg hvmNE, ← hvmEq]; rfl
      have hpaSpec : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv = addrFromPPtr (specPtr fp) :=
        (addr_specA fp).symm
      rw [hpaSpec, ← hsh, hlsh] at hDesc hAttr
      exact finish ew (.Frame fp sz rt dev true true asid1 ipa)
        (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid1, ipa.bv))))
        (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) (vmRightsOfA vm)
          (vmRightsOfA rt) (frameSizeOfA sz))
        (by simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by omega, hipa48⟩)
        ⟨⟨hr1, hr3, ⟨ha16, by simp, fun _ => ha1, fun _ => rfl⟩, hov⟩, rfl⟩
        (by intro h; cases h) (UA.of_shapeA rfl (by simp [isUtA])) (fun _ _ _ _ h => by cases h)
        ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
        (fun _ _ _ h => by cases h)
        (⟨by cases e <;> rfl, rfl, rfl, rfl⟩) ⟨hDesc, hAttr⟩
        (fun _ h => by unfold makeUserPte at h; cases h) hInv
        (by intro r hk; rcases hk with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  -- Split on mapped_asid != 0 (which is mp = true by CapWfA)
  cases mp
  · have hz : asid = 0#u64 := UScalar.eq_of_val_eq (hmz0 rfl)
    subst hz
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    rw [s2LimitEq_loc hnvIpa, bind_ok]
    let last := core.num.U64.wrapping_add ipa
      (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< (psA sz &&& 63#u64).val⟩ : U64) 1#u64)
    have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        NonDetE.whenE (last.bv > s2IpaLimit ∨ last.bv < ipa.bv) (NonDetE.throwError (.invalidArgument 0))
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s s2Geom (specPtr root) ipa.bv)
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        if vm' = ∅ then
          NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte .invalidPTE pos.slot)
        else
          NonDetE.returnOk (.map (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
            (some (asidOfA asid1, ipa.bv)))) cte
            (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
            pos.slot))).run σ := by
      rw [hD]; unfold decodeS2PageMapAt
      rw [run_liftME_congrA (run_bind_okA (by rw [checkVpAlignment_runA, if_neg hal]) _)]
      apply run_liftME_congrA
      change ((NonDetE.whenE (ipa.bv + mask (pageBitsForSize (frameSizeOfA sz)) > s2IpaLimit ∨
            ipa.bv + mask (pageBitsForSize (frameSizeOfA sz)) < ipa.bv) (NonDetE.throwError (SyscallError.invalidArgument 0))) >>=
          _).run σ = _
      rw [← last_eqA sz ipa]
    by_cases hgt : last > (⟨s2IpaLimit⟩ : U64)
    · rw [if_pos hgt, error.invalid_arg, bind_ok]
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD1]
      have hgt' : last.bv > s2IpaLimit := hgt
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos (Or.inl hgt')]; rfl) _)
    rw [if_neg hgt]
    by_cases hlt : last < ipa
    · rw [if_pos hlt, error.invalid_arg, bind_ok]
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD1]
      have hlt' : last.bv < ipa.bv := hlt
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos (Or.inr hlt')]; rfl) _)
    rw [if_neg hlt]
    have hnot : ¬ (last.bv > s2IpaLimit ∨ last.bv < ipa.bv) := by
      rintro (h | h)
      · exact hgt h
      · exact hlt h
    have hipa48 : ipa.val < 2 ^ 48 := by
      have h1 : last.val ≤ s2IpaLimit.toNat := Nat.not_lt.mp hgt
      have h2 : ipa.val ≤ last.val := Nat.not_lt.mp hlt
      have h3 := s2IpaLimit_lt48
      omega
    exact tail hipa48 (by
      rw [hD1]
      exact run_liftME_congrA (run_bind_okA (by rw [NonDetE.whenE, if_neg hnot]; rfl) _))
  · have hnz : asid ≠ 0#u64 := hmz1 rfl
    rw [if_pos (bne_iff_ne.2 hnz)]
    have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        NonDetE.whenE (asidOfA asid ≠ asidOfA asid1) (NonDetE.throwError (.invalidCapability 1))
        NonDetE.whenE (va.bv ≠ ipa.bv) (NonDetE.throwError (.invalidArgument 0))
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s s2Geom (specPtr root) ipa.bv)
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        if vm' = ∅ then
          NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev none) cte .invalidPTE pos.slot)
        else
          NonDetE.returnOk (.map (.ext (.stage2FrameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
            (some (asidOfA asid1, ipa.bv)))) cte
            (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
            pos.slot))).run σ := by
      rw [hD]; unfold decodeS2PageMapAt
      rw [run_liftME_congrA (run_bind_okA (by rw [checkVpAlignment_runA, if_neg hal]) _)]
      apply run_liftME_congrA
      simp only [mapDataA, ↓reduceIte]
    by_cases hae : asid = asid1
    swap
    · rw [if_pos (bne_iff_ne.2 hae), error.invalid_cap, bind_ok]
      have hae' : asidOfA asid ≠ asidOfA asid1 := fun heq => hae (UScalar.eq_of_val_eq (by
        have := congrArg BitVec.toNat heq
        simp only [asidOfA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt has16, Nat.mod_eq_of_lt ha16] at this
        exact this))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      rw [hD1]
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos hae']; rfl) _)
    subst hae
    rw [if_neg (by simp)]
    by_cases hve : va = ipa
    swap
    · rw [if_pos (bne_iff_ne.2 hve), error.invalid_arg, bind_ok]
      have hve' : va.bv ≠ ipa.bv := fun heq => hve (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD1]
      exact run_liftME_errA ((run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _).trans
        (run_bind_errorA (by rw [NonDetE.whenE, if_pos hve']; rfl) _))
    subst hve
    rw [if_neg (by simp)]
    exact tail (h16_of_mp rfl) (by
      rw [hD1]
      exact run_liftME_congrA ((run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _).trans
        (run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _)))

end s2Map

/-! ## HighVSpace `decode_high_page_map` refinement -/

section hiMap
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

set_option maxHeartbeats 4000000 in
/-- **`vspace.decode_high_page_map` against `decodeHighPageMap`** (module docstring). -/
theorem hi_map_frame_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s))
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp false asid va)
    (FP : FrPlA sz fp mp asid)
    (p1 asid1 : U64) (mp1 : Bool) (h16 : asid1.val < 2 ^ 16)
    (vaddr rightsMask vm attr : U64)
    (hvmEq : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv))
    {D : Set (Except SyscallError Fl4ArchInvocation × State Unit) × Prop}
    (hD : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace
      (decodeHighPageMap (Z := Unit) cte (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (mapDataA mp asid va)) (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1))
        vaddr.bv rightsMask.bv attr.bv)).run σ) :
    vspace.decode_high_page_map st ar s a (cslotAddrA cte)
      { ptr := fp, size := sz, rights := rt, is_device := dev, mapped := mp, is_ept := false, asid := asid, vaddr := va }
      (.HighVSpace p1 mp1 asid1) vaddr vm attr ⦃ res => VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨has16, hmz0, hmz1, _⟩, hov⟩, -⟩ := hrel0
  have hcanP : CapRt.Canonical fp := by
    have := CapRt.decodeF_encWf (L.mem s (cslotAddrA cte)).bv (L.mem s (wa (cslotAddrA cte) 8#u64)).bv
    change CapRt.EncWf (capAtA (L.mem s) (cslotAddrA cte)) at this
    rw [hcap] at this
    exact this.1
  have hsh63 : (psA sz &&& 63#u64).val < 64 := by cases sz <;> decide
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => let ⟨es, hk, _⟩ := E.j.1.ext.s2root r hr; ⟨es, hk⟩
  unfold vspace.decode_high_page_map
  rw [cur_thread_ok, bind_ok]
  refine WP.spec_bind (check_high_vspaceA E.j.1.vs hX p1 asid1 1#u64 mp1 (lt_of_lt_of_eq h16 (by norm_num))) fun r hr => ?_
  rcases r with ⟨root, asid'⟩ | err
  swap
  · obtain ⟨e', he', hrel⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok, WP.spec_ok]
    refine ⟨rfl, rfl, e', ?_, hrel⟩
    rw [hD]; unfold decodeHighPageMap
    exact run_liftME_errA (run_bind_errorA he' _)
  obtain ⟨⟨rfl, rfl⟩, hrY, has1nz, hchk⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, page_shift_eqA, lift]
  rw [CapRt.shl_u64_eq 1#u64 _ hsh63]
  simp only [bind_ok, lift]
  rw [align_check_eqA sz vaddr]
  by_cases hal : vaddr.bv &&& mask (pageBitsForSize (frameSizeOfA sz)) ≠ 0
  · simp only [decide_eq_true hal, ↓reduceIte]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .alignmentError, ?_, Or.inl trivial⟩
    rw [hD]; unfold decodeHighPageMap
    exact run_liftME_errA ((run_bind_okA hchk _).trans (run_bind_errorA (by rw [checkVpAlignment_runA, if_pos hal]) _))
  simp only [decide_eq_false hal, Bool.false_eq_true, ↓reduceIte]
  -- Common tail after the mapped check
  have tail (f' : vspace.FrameCap)
      (hD2 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        let last := vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz))
        NonDetE.whenE (vaddr.bv < highVSpaceBase ∨ last ≥ highVSpaceTop ∨ last < vaddr.bv)
          (NonDetE.throwError (.invalidArgument 0))
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s highGeom (specPtr p1) vaddr.bv)
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (asidOfA asid1, vaddr.bv))) cte
          (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
          pos.slot))).run σ) :
      (let last := core.num.U64.wrapping_add vaddr
          (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< (psA sz &&& 63#u64).val⟩ : U64) 1#u64)
        if vaddr < fl4_abi.consts.HIGH_VSPACE_BASE then do
          let r1 ← error.invalid_arg Unit 0#u64; ok (r1, s, a)
        else if last >= fl4_abi.consts.HIGH_VSPACE_TOP then do
          let r1 ← error.invalid_arg Unit 0#u64; ok (r1, s, a)
        else if last < vaddr then do
          let r1 ← error.invalid_arg Unit 0#u64; ok (r1, s, a)
        else do
          let lu ← vspace.lookup_pt_slot st s p1 vaddr
          if lu.shift != psA sz then
            ok (core.result.Result.Err (error.Exc.Sys (error.SysError.FailedLookup false (error.LookupFault.MissingCapability lu.shift))), s, a)
          else do
            let cap_read ← vspace.rights_readable rt
            let i7 ← layout.paddr fp
            let ew ← vspace.make_user_page i7 vm cap_read attr (psA sz)
            let s1 ← sched.set_thread_state st s (L.curW s) sched.TS_RESTART
            let s2 ← obj.Slot.set_cap st (cslotAddrA cte) s1 (.Frame fp sz rt dev true false asid1 vaddr)
            let (s3, a1) ← vspace.install_page st ar s2 a lu ew 0#u64 asid1 vaddr f' attr true
            ok (core.result.Result.Ok (), s3, a1)) ⦃ res => VsTopPostA (L := L) AR Z OS m σ D s a res ⦄ := by
    let last := core.num.U64.wrapping_add vaddr
      (core.num.U64.wrapping_sub (⟨(1#u64 : U64).bv <<< (psA sz &&& 63#u64).val⟩ : U64) 1#u64)
    have hBase : fl4_abi.consts.HIGH_VSPACE_BASE.bv = highVSpaceBase := by
      unfold fl4_abi.consts.HIGH_VSPACE_BASE highVSpaceBase; decide
    have hTop : fl4_abi.consts.HIGH_VSPACE_TOP.bv = highVSpaceTop := by
      unfold fl4_abi.consts.HIGH_VSPACE_TOP highVSpaceTop; decide
    by_cases h1 : vaddr < fl4_abi.consts.HIGH_VSPACE_BASE
    · rw [if_pos h1, error.invalid_arg, bind_ok]
      have h1' : vaddr.bv < highVSpaceBase := by rw [← hBase]; exact h1
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD2]
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos (Or.inl h1')]; rfl) _)
    rw [if_neg h1]
    by_cases h2 : last ≥ fl4_abi.consts.HIGH_VSPACE_TOP
    · rw [if_pos h2, error.invalid_arg, bind_ok]
      have h2' : vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz)) ≥ highVSpaceTop := by
        rw [← hTop, ← last_eqA]; exact h2
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD2]
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos (Or.inr (Or.inl h2'))]; rfl) _)
    rw [if_neg h2]
    by_cases h3 : last < vaddr
    · rw [if_pos h3, error.invalid_arg, bind_ok]
      have h3' : vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz)) < vaddr.bv := by
        rw [← last_eqA]; exact h3
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD2]
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos (Or.inr (Or.inr h3'))]; rfl) _)
    rw [if_neg h3]
    have hnot : ¬ (vaddr.bv < highVSpaceBase ∨ vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz)) ≥ highVSpaceTop ∨
        vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz)) < vaddr.bv) := by
      rintro (h | h | h)
      · exact h1 (by rw [← hBase] at h; exact h)
      · exact h2 (by rw [← hTop, ← last_eqA] at h; exact h)
      · exact h3 (by rw [← last_eqA] at h; exact h)
    have hlo : fl4_abi.consts.HIGH_VSPACE_BASE ≤ vaddr := Nat.not_lt.mp h1
    have hactY := activeHighRootA_of_vspaceForAsid E.j.1.vs hX hrY
      (vspaceForAsid_of_checkExtRootA (by decide) hchk)
    refine WP.spec_bind (lookup_pt_slot_hiA E.j.1.vs E.j.1.ext hrY hactY (hi_idx39_eq vaddr hlo))
      fun lu ⟨hlsh, hslR⟩ => ?_
    have hsl : SlotRelE (G1E Z.S1 Z.Lv) (TopHiE Z.Y) lu.slot
        (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).slot
        (extLookupSlot σ highGeom (specPtr p1) vaddr.bv).shift :=
      hslR.mono (fun _ _ g => g.1) (fun _ _ _ ht => ht.toTopHiE)
    let pos := extLookupSlot σ highGeom (specPtr p1) vaddr.bv
    have hD3 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (asidOfA asid1, vaddr.bv))) cte
          (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
          pos.slot))).run σ := by
      rw [hD2]
      exact run_liftME_congrA ((run_bind_okA (by rw [NonDetE.whenE, if_neg hnot]; rfl) _).trans
        (run_bind_okA (liftE_runA (m := NonDet.gets _) rfl) _))
    by_cases hsh : lu.shift = psA sz
    swap
    · rw [if_pos (bne_iff_ne.2 hsh)]
      have hne : pos.shift ≠ pageBitsForSize (frameSizeOfA sz) := fun heq =>
        hsh (UScalar.eq_of_val_eq (by rw [hlsh, heq, ← pbfs_eqA]))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .failedLookup false (.missingCapability pos.shift), ?_, ?_⟩
      · rw [hD3]
        exact run_liftME_errA (run_bind_errorA (by
          simp only [NonDetE.unlessE, hne, ↓reduceIte, NonDetE.throwError]; rfl) _)
      · exact Or.inl ⟨rfl, hlsh.symm⟩
    rw [if_neg (by rw [hsh, bne_self_eq_false]; exact Bool.false_ne_true)]
    have hpsEq : pos.shift = pageBitsForSize (frameSizeOfA sz) := by rw [← hlsh, hsh, pbfs_eqA]
    rw [rights_readableA, bind_ok,
      show layout.paddr fp = ok (core.num.U64.wrapping_sub fp layout.PPTR_BASE) from rfl, bind_ok]
    refine WP.spec_bind (mup_specA _ vm attr (psA sz) _) fun ew hew => ?_
    have hEnc : CapRt.EncWf (.Frame fp sz rt dev true false asid1 vaddr) := by
      simp only [CapRt.EncWf]; exact ⟨hcanP, by omega, by omega, hi_canA vaddr hlo⟩
    have hca : CapRelA (.Frame fp sz rt dev true false asid1 vaddr)
        (.archObjectCap (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (some (asidOfA asid1, vaddr.bv)))) :=
      ⟨⟨hr1, hr3, ⟨h16, by simp, fun _ => has1nz, by simp⟩, hov⟩, rfl⟩
    obtain ⟨x, s2, σ2, _, hst, hset, hsc, hσ2, HS, hksb2, R2, hcpu2, hwi2, hJ2, hFr2⟩ :=
      restart_setcapJA E RS cte hab hos hEnc hca
    rw [hst, bind_ok, hsc, bind_ok]
    have hcap0 : capA st s (cslotAddrA cte) = .Frame fp sz rt dev mp false asid va := by
      rw [← capAtA_eq]; exact hcap
    obtain ⟨J2, T2⟩ := hJ2 hTr hnul (by intro h; cases h) (by rw [hcap0]; intro h; cases h)
      (by rw [hcap0]; exact UA.of_shapeA rfl (by simp [isUtA]))
      ⟨fun _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), fun _ _ => Or.inr ⟨by
          have hb : fl4_abi.consts.HIGH_VSPACE_BASE.val = 18446743936270598144 := by
            unfold fl4_abi.consts.HIGH_VSPACE_BASE; decide
          have : fl4_abi.consts.HIGH_VSPACE_BASE.val ≤ vaddr.val := hlo
          omega, by
          have ht : fl4_abi.consts.HIGH_VSPACE_TOP.val = 18446744056529682432 := by
            unfold fl4_abi.consts.HIGH_VSPACE_TOP; decide
          have h2' : last.val < fl4_abi.consts.HIGH_VSPACE_TOP.val := Nat.lt_of_not_ge h2
          have h3' : vaddr.val ≤ last.val := Nat.not_lt.mp h3
          omega⟩⟩ (PtSrcA.nopt fun _ _ _ _ h => by cases h)
    have hSlotAl : Aligned lu.slot := by
      rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
      · rw [hluEq]; exact peAF_alignedA (E.j.1.vs.al_mod ht) hi
      · rw [hluEq]; exact peAF_alignedA (waWin_modA (E.j.1.vs.yal y hy)) hj
    refine WP.spec_bind (install_page_hiA K J2.1.ar lu ew 0#u64 asid1 vaddr attr _ hSlotAl) fun r ⟨hW, hAR'⟩ => ?_
    let pte := makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv)
      (vmRightsOfA vm) (vmRightsOfA rt) (frameSizeOfA sz)
    have hExtOk : ExtSlotOkX σ2 pos.slot := extSlotOk_of_hiSlotA J2.1.vs hsl
    have hPerf := performExtMap_memA (pte := pte) hσ2 hExtOk
    have hnotPt : ∀ ppn, pte ≠ .pageTablePTE ppn := fun _ h => by unfold pte makeUserPte at h; cases h
    have hInv : D = ({(.ok (.extVSpace (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
        (some (asidOfA asid1, vaddr.bv))) cte pte pos.slot)), σ)}, False) := by
      rw [hD3]
      apply run_liftME_okA
      rw [run_bind_okA (by simp only [NonDetE.unlessE, hpsEq, ↓reduceIte]; rfl), ← hvmEq]; rfl
    have hfa2 : ∀ w, FootA (L := L) Z s2 w → Aligned w :=
      FootA.aligned J2.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hksb2]; exact bxi_nodes E.sys.ent.bxi c hc o h1 h2)
        E.scAl E.ap.vcAl
    have hEO2 : ExtTabOffA (L := L) Z m s2 := hEO.of_ksA hksb2 hcpu2
    have hTO2 : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s2 q := fun q hq => (hTO q hq).of_ksA hksb2 hcpu2
    have hK2 : Aligned (L.ksb s2) := hksb2 ▸ hK
    have hT2 : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s2) := hksb2 ▸ hT
    have hpaSpec : (core.num.U64.wrapping_sub fp layout.PPTR_BASE).bv = addrFromPPtr (specPtr fp) :=
      (addr_specA fp).symm
    have hPteAt (k : Nat) (hk1 : 0 < k) (hk3 : k ≤ 3) (hshk : shiftA k = (psA sz).val) :
        PteRelA Z.S1 Z.Lv k ew pte := by
      have hkEq : decide (k = 3) = decide (psA sz = 12#u64) := by
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
          cases sz <;> simp [shiftA, psA] at hshk ⊢
      have hsmEq : decide (frameSizeOfA sz = .armSmallPage) = decide (k = 3) := by
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;>
          cases sz <;> simp [shiftA, psA, frameSizeOfA] at hshk ⊢
      have h1 := pteRel_mupA (Tb := Z.S1) (Lv := Z.Lv) hk1 hk3 (R := vmRightsOfA rt) rfl
        (by rw [hkEq]; exact hew) (by rw [hshk]; exact FP.al) FP.pa
      unfold pte makeUserPte
      rw [hsmEq, ← hpaSpec]
      exact h1
    have hJ3 : JAtZAX (L := L) AR Z r.1 r.2 (extSlotWriteX σ2 pos.slot pte) m := by
      rcases hsl with ⟨t, i, ⟨ht, h1t, hst⟩, hi, hluEq, hslEq⟩ | ⟨y, j, hy, hj, hluEq, hslEq, hshEq⟩
      · rw [hluEq] at hW
        rw [hslEq]
        have h3t : Z.Lv t ≤ 3 := J2.1.vs.lv t ht
        have hshk : shiftA (Z.Lv t) = (psA sz).val := by
          unfold shiftA; rw [← hst, ← hlsh, hsh]
        have hV3 := J2.1.vs.of_ptWriteMapE hK2 ht h1t hi (hT2 t i hi (Or.inr (Or.inr (Or.inl ht))))
          (hPteAt (Z.Lv t) (by omega) h3t hshk) hW.2.2
          (fun _ h => by unfold pte makeUserPte at h; cases h)
        have hE3 := J2.1.ext.of_vsWriteE (mem' := L.mem r.1) J2.1.vs.yal (Or.inr (Or.inl ht)) (J2.1.vs.al t ht) hi
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)]) (Or.inl ht)
          (fun hp => by obtain ⟨_, h1, -⟩ := J2.1.vs.pool t hp; obtain ⟨_, h2, -⟩ := J2.1.vs.pt t ht; rw [h1] at h2; cases h2)
          (slotObjPtE (J2.1.vs.al_mod ht) hi) pte
        have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inr (Or.inr ht)) hW.1 hW.2.1
          (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm (hne i hi))])
          (Or.inr (Or.inr (Or.inr ht))) (fun p hp =>
            kheap_writeX (by rw [slotObjPtE (J2.1.vs.al_mod ht) hi]; exact hp))
          (hshr_oneA (q := t) (i := i) (J2.1.vs.al_mod ht) (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
            (fun h => (s2Entry_offA J2.1.ext (J2.1.vs.al_mod ht) hi (Or.inr (Or.inl ht)) h).elim)
            (fun h => by
              obtain ⟨pt0, hk0, -, -⟩ := J2.1.vs.pt t ht
              refine h.notTab_of_rel hV3 rfl ht hi (pt := Fl4SpecA64.ptUpd pt0 i.bv pte) ?_ (fun ppn e => hnotPt ppn ?_)
              · rw [extPtSetE hk0 (J2.1.vs.al_mod ht) hi]; simp [ptSetA, setObjA]
              · rw [ptApply_updA pt0 hi hi, if_pos rfl] at e; exact e))
          (by rw [hW.1]; exact hV3) hE3
        exact hJ'.of_arA hAR'
      · rw [hluEq] at hW
        rw [hslEq]
        have hshk : shiftA 1 = (psA sz).val := by
          have : pos.shift = 30 := hshEq
          rw [← hlsh, hsh] at this; unfold shiftA; omega
        have hV3 := J2.1.vs.of_hiRootWriteMapE hK2 hy hj (hT2 (wa y 4096#u64) j hj (Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩))))
          (hPteAt 1 (by omega) (by omega) hshk) (J2.1.ext.ypp y hy) hW.2.2
          (fun _ h => by unfold pte makeUserPte at h; cases h)
        have hE3 := J2.1.ext.of_vsWriteE (mem' := L.mem r.1) J2.1.vs.yal (Or.inr (Or.inr ⟨y, hy, rfl⟩))
          (Nat.dvd_of_mod_eq_zero (waWin_modA (J2.1.vs.yal y hy))) hj
          (fun b hb hne => by rw [hW.2.2 b hb, if_neg (Ne.symm hne)]) (sl := .root (specPtr y) j.val) (Or.inr hy)
          (fun hp => J2.1.ext.ypg y hy (Or.inl hp)) rfl pte
        have hJ' := J2.of_extPageA hfa2 hTO2 hEO2 (Or.inr (Or.inl ⟨y, hy, rfl⟩)) hW.1 hW.2.1
          (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm (hne j hj))])
          (Or.inr (Or.inl hy)) (fun p hp => kheap_writeX (sl := .root (specPtr y) j.val) (pte := pte) hp)
          (hshr_oneA (q := core.num.U64.wrapping_add y 4096#u64) (i := j) (waWin_modA (J2.1.vs.yal y hy)) (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
            (fun h => (s2Entry_offA J2.1.ext (waWin_modA (J2.1.vs.yal y hy)) hj (Or.inr (Or.inr ⟨y, hy, rfl⟩)) h).elim)
            (fun h => by
              obtain ⟨l1, hk0, -⟩ := J2.1.vs.high y hy
              refine h.notTab_of_relHi hV3 rfl hy hj (extRootSetE hk0 j.val pte) (fun ppn e => hnotPt ppn ?_)
              simpa using e))
          (by rw [hW.1]; exact hV3) hE3
        exact hJ'.of_arA hAR'
    have hoffOS : ¬ InOS OS lu.slot := by
      have hft : VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) lu.slot := by
        rcases hsl with ⟨t, i, ⟨ht, -⟩, hi, hluEq, -⟩ | ⟨y, j, hy, hj, hluEq, -, -⟩
        · rw [hluEq]; exact .pt t i ht hi
        · rw [hluEq]; exact .high y j hy hj
      exact (E.ap.vs lu.slot hft).1
    have hOSK : OSKeep st OS s2 r.1 :=
      osKeep_tabWriteA E.sys.ent.os hoffOS (fun w hw hne => by rw [hW.2.2 w hw, if_neg (Ne.symm hne)])
    have hTree3 : TreeA st OS Z.G.chains Z.G.par r.1 := T2.keepO hOSK
    have hCarry3 : CarryA Z (L.mem s) σ → CarryA Z (L.mem r.1) (extSlotWriteX σ2 pos.slot pte) := by
      have hTy : TyKeepA σ (extSlotWriteX σ2 pos.slot pte) :=
        TyKeepA.trans (setThreadState_tyA σ.curThread .restart σ _ (by rw [hset]; rfl))
          (TyKeepA.trans (setCap_tyA _ cte _ _ hσ2)
            (storeExtSlot_tyA pos.slot pte _ _ (by rw [storeExtSlot_runX hExtOk pte]; rfl)))
      have hFr3 : SlotFrA (L := L) OS (cslotAddrA cte) (.Frame fp sz rt dev true false asid1 vaddr) s r.1 :=
        hFr2.keepR hos hOSK
      exact fun C => C.of_slotFrA RS.sub hTr hFr3 rfl rfl (fun _ h => h) (fun _ h => h)
        (fun _ _ _ h => by cases h) (by rw [hcap]; exact ⟨rfl, rfl, rfl, rfl⟩) hTy
    exact (WP.spec_ok _).2 ⟨.extVSpace (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
      (some (asidOfA asid1, vaddr.bv))) cte pte pos.slot),
      by rw [hInv]; exact ⟨rfl, not_false⟩, stUpdA σ σ.curThread x .restart, hset,
      extSlotWriteX σ2 pos.slot pte, [], hPerf, Z, rfl, rfl, hJ3, hTree3, hCarry3⟩
  -- Split on f.asid != 0 (which is mp = true by CapWfA)
  change (if (asid != 0#u64) = true then _ else _) ⦃ _ ⦄
  cases mp
  · have hz : asid = 0#u64 := UScalar.eq_of_val_eq (hmz0 rfl)
    subst hz
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact tail _ (by
      rw [hD]; unfold decodeHighPageMap; dsimp only
      have hchk1 : (checkExtRoot .high (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) 1).run σ =
          ({(.ok (specPtr p1, asidOfA asid1), σ)}, False) := hchk
      exact run_liftME_congrA ((run_bind_okA hchk1 _).trans
        ((run_bind_okA (by rw [checkVpAlignment_runA, if_neg hal]) _).trans
          (run_bind_okA (by simp [mapDataA]; rfl) _))))
  · have hnz : asid ≠ 0#u64 := hmz1 rfl
    rw [if_pos (bne_iff_ne.2 hnz)]
    have hD1 : D = (NonDetE.liftME Fl4ArchInvocation.extVSpace (do
        NonDetE.whenE (asidOfA asid ≠ asidOfA asid1) (NonDetE.throwError (.invalidCapability 1))
        NonDetE.whenE (va.bv ≠ vaddr.bv) (NonDetE.throwError (.invalidArgument 0))
        let last := vaddr.bv + mask (pageBitsForSize (frameSizeOfA sz))
        NonDetE.whenE (vaddr.bv < highVSpaceBase ∨ last ≥ highVSpaceTop ∨ last < vaddr.bv)
          (NonDetE.throwError (.invalidArgument 0))
        let pos ← NonDetE.liftE (NonDet.gets fun s : State Unit => extLookupSlot s highGeom (specPtr p1) vaddr.bv)
        NonDetE.unlessE (pos.shift = pageBitsForSize (frameSizeOfA sz))
          (NonDetE.throwError (.failedLookup false (.missingCapability pos.shift)))
        let vm' := maskVmRights (vmRightsOfA rt) (dataToRights rightsMask.bv)
        NonDetE.returnOk (.map (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev
          (some (asidOfA asid1, vaddr.bv))) cte
          (makeUserPte (addrFromPPtr (specPtr fp)) (attribsFromWord attr.bv) vm' (vmRightsOfA rt) (frameSizeOfA sz))
          pos.slot))).run σ := by
      rw [hD]; unfold decodeHighPageMap; dsimp only
      have hchk1 : (checkExtRoot .high (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) 1).run σ =
          ({(.ok (specPtr p1, asidOfA asid1), σ)}, False) := hchk
      rw [run_liftME_congrA ((run_bind_okA hchk1 _).trans (run_bind_okA (by rw [checkVpAlignment_runA, if_neg hal]) _))]
      apply run_liftME_congrA
      simp only [mapDataA, ↓reduceIte]
    by_cases hae : asid = asid1
    swap
    · rw [if_pos (bne_iff_ne.2 hae), error.invalid_cap, bind_ok]
      have hae' : asidOfA asid ≠ asidOfA asid1 := fun heq => hae (UScalar.eq_of_val_eq (by
        have := congrArg BitVec.toNat heq
        simp only [asidOfA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt has16, Nat.mod_eq_of_lt h16] at this
        exact this))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      rw [hD1]
      exact run_liftME_errA (run_bind_errorA (by rw [NonDetE.whenE, if_pos hae']; rfl) _)
    subst hae
    rw [if_neg (by simp)]
    by_cases hve : va = vaddr
    swap
    · rw [if_pos (bne_iff_ne.2 hve), error.invalid_arg, bind_ok]
      have hve' : va.bv ≠ vaddr.bv := fun heq => hve (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidArgument 0, ?_, Or.inl rfl⟩
      rw [hD1]
      exact run_liftME_errA ((run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _).trans
        (run_bind_errorA (by rw [NonDetE.whenE, if_pos hve']; rfl) _))
    subst hve
    rw [if_neg (by simp)]
    exact tail _ (by
      rw [hD1]
      exact run_liftME_congrA ((run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _).trans
        (run_bind_okA (by rw [NonDetE.whenE, if_neg (by simp)]; rfl) _)))

end hiMap

/-! ## Combined `ARMPageMap` top (all frame and extra-cap combinations) -/

section pageMapAll
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {s : S} {a : A} {σ : State Unit} {m : McState}
variable {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}

private theorem vm_rangeA (rt : U64) (r : capability.Rights) :
    capability.mask_vm_rights rt r ⦃ vm =>
      vm = capability.VM_KERNEL_ONLY ∨ vm = capability.VM_READ_ONLY ∨ vm = capability.VM_READ_WRITE ⦄ := by
  unfold capability.mask_vm_rights
  repeat (first | exact (WP.spec_ok _).2 (by simp) | split)

private theorem isPageFlush_pgMapA :
    isPageFlushLabel (invocationType (specLabelWord (archL .armPageMap))) = false := by
  rw [invType_pgMapA]; rfl

private theorem dec_pgMap_s1_noExtRootA (calling : Bool) (args : List Data) (xSlot : CapRef) (cte : CslotPtr)
    (exs : List (Cap × CslotPtr)) (p : ObjRef) (R : CapRights) (sz : VMPageSize) (dev : Bool)
    (mp : Option (Asid × VSpaceRef))
    (hno : ∀ c sl rest, exs = (c, sl) :: rest →
      (∀ q a, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q a))) ∧
      (∀ q a, c ≠ .archObjectCap (.ext (.highVSpaceCap q a)))) :
    fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageMap) args xSlot cte
      (.frameCap p R sz dev mp) exs =
    NonDetE.liftME Fl4ArchInvocation.spec
      (archDecodeInvocation (specLabelWord (archL .armPageMap)) args xSlot cte
        (.frameCap p R sz dev mp) exs) := by
  unfold fl4ArchDecodeInvocation
  simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
    show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
    isPageFlush_pgMapA,
    show archL .armPageMap ≠ archL .armPageUnmap by decide,
    ↓reduceIte, Bool.false_eq_true]
  by_cases h : args.length > 2 ∧ exs.length > 0
  · rw [if_pos ⟨trivial, h⟩]
    cases exs with
    | nil => simp at h
    | cons x rest =>
      obtain ⟨h1, h2⟩ := hno x.1 x.2 rest rfl
      dsimp only [List.getElem?_cons_zero, Fl4SpecA64.the]
      cases hx : x.1 with
      | archObjectCap ac =>
        cases ac with
        | ext e =>
          cases e with
          | stage2VSpaceCap q a => exact (h1 q a hx).elim
          | highVSpaceCap q a => exact (h2 q a hx).elim
          | stage2FrameCap _ _ _ _ _ => rfl
        | _ => rfl
      | _ => rfl
  · rw [if_neg (fun ⟨_, h'⟩ => h h')]

set_option maxHeartbeats 4000000 in
/-- **All `ARMPageMap` arms** (Stage-1, Stage-2, `ArmHighVSpace`, plain and `is_ept` frames),
retiring `NoExtXA` and `e = false` via `CapWfA`'s canonical frame form. -/
theorem page_map_all_jA {ar : machine.Arch A} (K : ArchKeepsA ar AR)
    (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m) (RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s)
    (hTO : ∀ q ∈ Z.S1, TabOffA (L := L) Z m s q) (hEO : ExtTabOffA (L := L) Z m s)
    (hK : Aligned (L.ksb s)) (hT : OffAsE Z.Pp Z.S1 Z.X Z.Y Z.T2 (L.ksb s)) (hIpa : S2IpaE ar a)
    (hTr : TreeA st OS Z.G.chains Z.G.par s) (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hos : cslotAddrA cte ∈ OS)
    (fp rt asid va : U64) (sz : capability.FrameSize) (dev mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp sz rt dev mp e asid va)
    (FP : FrPlA sz fp mp asid)
    (length buf : U64) (call calling : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : CapRef) (exs : List (Cap × CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst)) :
    vspace.decode_frame st ar s a fl4_abi.label.ARMPageMap length (cslotAddrA cte)
      (.Frame fp sz rt dev mp e asid va) call buf ex ⦃ res =>
      VsTopPostA (L := L) AR Z OS m σ ((fl4ArchDecodeInvocation (Z := Unit) calling
        (archL .armPageMap) (args.map UScalar.bv) xSlot cte
        (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va)) exs).run σ) s a res ⦄ := by
  obtain ⟨c0, -, hrel0⟩ := StateRelA.getAbsA E.j.1.st hab
  rw [hcap] at hrel0
  obtain ⟨⟨hr1, hr3, ⟨has16, hmz0, hmz1, hemp1⟩, hov⟩, -⟩ := hrel0
  have hX : ∀ r ∈ Z.X, ∃ es, σ.kheap (specPtr r) = some (.archObj (.ext (.stage2Root es))) :=
    fun r hr => let ⟨es, hk, _⟩ := E.j.1.ext.s2root r hr; ⟨es, hk⟩
  -- First check if e = false and extra cap is neither Ept nor HighVSpace -> delegate to existing page_map_jA
  by_cases hS1 : e = false ∧ (∀ p l mp1 a1 v1, capAtA (L.mem s) x0 ≠ .Ept p l mp1 a1 v1) ∧
      (∀ p mp1 a1, capAtA (L.mem s) x0 ≠ .HighVSpace p mp1 a1)
  · obtain ⟨rfl, hneEpt, hneHi⟩ := hS1
    have hno : ∀ c sl rest, exs = (c, sl) :: rest →
        (∀ q a, c ≠ .archObjectCap (.ext (.stage2VSpaceCap q a))) ∧
        (∀ q a, c ≠ .archObjectCap (.ext (.highVSpaceCap q a))) := by
      rintro c sl rest rfl
      rcases hex with ⟨-, hnil⟩ | ⟨-, -, a', rest', ⟨-, habs⟩, hm⟩
      · simp at hnil
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      generalize hcc : capAtA (L.mem s) x0 = cc at hneEpt hneHi habs
      cases cc with
      | Ept _ _ _ _ _ => exact (hneEpt _ _ _ _ _ rfl).elim
      | HighVSpace _ _ _ => exact (hneHi _ _ _ rfl).elim
      | Frame _ _ _ _ _ isE _ _ =>
        cases isE <;> constructor <;> intro q a h <;> simp [CapEqA, absCapA, absFrameE] at habs <;> rw [← habs] at h <;> cases h
      | PageTable p m asid va =>
        cases m
        · constructor <;> intro q a h <;> simp [CapEqA, absCapA] at habs <;> rw [← habs] at h <;> cases h
        · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp habs
          constructor <;> intro q a h <;> cases h
      | _ => constructor <;> intro q a h <;> simp [CapEqA, absCapA] at habs <;> rw [← habs] at h <;> cases h
    rw [show absFrameE false (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) =
      .frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va) from rfl,
      dec_pgMap_s1_noExtRootA calling _ xSlot cte exs _ _ _ _ _ hno]
    exact vsTop_ofPgMapA (page_map_jA ar K E RS cte hab hos hcap FP _ invType_pgMapA length buf args hlen hargs call
      x0 hx0 exs hex hneEpt hneHi hTr hnul hTO)
  -- Otherwise, unfold decode_frame -> decode_page_map
  have hct : sched.cur_thread st s = ok (L.curW s) := cur_thread_ok s
  unfold vspace.decode_frame
  simp only [vspace.as_frame, hct, bind_ok, ↓reduceIte]
  unfold vspace.decode_page_map
  rw [hct, bind_ok, vspace.extra, hx0, bind_ok]
  simp only [show ¬ (0#usize ≥ 3#usize) by decide, ↓reduceIte, obj.Slot.is_null, bind_ok]
  -- Truncated message cases (x0 = 0 or length < 3)
  by_cases hx0z : x0 = 0#u64
  · simp only [hx0z, decide_true, ↓reduceIte, bind_ok, error.truncated]
    have hnil : exs = [] := by
      rcases hex with ⟨-, h⟩ | ⟨hne, -⟩
      · exact List.map_eq_nil_iff.mp h
      · exact (hne hx0z).elim
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    subst hnil
    cases e <;> (
      unfold fl4ArchDecodeInvocation
      simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
        show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
        isPageFlush_pgMapA,
        show archL .armPageMap ≠ archL .armPageUnmap by decide,
        List.length_nil, gt_iff_lt, Nat.not_lt_zero, and_false, ↓reduceIte, Bool.false_eq_true]
      apply run_liftME_errA
      try unfold absFrameE
      unfold archDecodeInvocation decodeFrameInvocation
      rw [invType_pgMapA]
      exact frDec_truncA (specLabelWord (archL .armPageMap)) _ _ _ _ _ _ _ _ _ (by simp))
  simp only [decide_eq_false hx0z, Bool.false_eq_true, ↓reduceIte, bind_ok]
  by_cases hlen3 : length ≥ 3#u64
  swap
  · rw [if_neg hlen3, error.truncated, bind_ok]
    have hlt3 : (args.map UScalar.bv).length < 3 := by
      rw [List.length_map, ← hlen]; exact Nat.lt_of_not_ge hlen3
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .truncatedMessage, ?_, Or.inl trivial⟩
    cases e <;> (
      unfold fl4ArchDecodeInvocation
      simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
        show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
        isPageFlush_pgMapA,
        show archL .armPageMap ≠ archL .armPageUnmap by decide,
        gt_iff_lt, show ¬ 2 < (args.map UScalar.bv).length by omega, false_and, and_false, ↓reduceIte, Bool.false_eq_true]
      apply run_liftME_errA
      try unfold absFrameE
      unfold archDecodeInvocation decodeFrameInvocation
      rw [invType_pgMapA]
      exact frDec_truncA (specLabelWord (archL .armPageMap)) _ _ _ _ _ _ _ _ _ (by omega))
  rw [if_pos hlen3]
  have hlenA : 3 ≤ args.length := by rw [← hlen]; exact hlen3
  obtain ⟨a0, a1, a2, restA, rfl⟩ : ∃ a0 a1 a2 rest, args = a0 :: a1 :: a2 :: rest := by
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩ <;> simp at hlenA
    exact ⟨a0, a1, a2, rest, rfl⟩
  rw [hargs 0#u64 a0 rfl, bind_ok, hargs 1#u64 a1 rfl, bind_ok, hargs 2#u64 a2 rfl, bind_ok]
  rcases hex with ⟨hz, -⟩ | ⟨-, habx, vc, restX, hrelX, hmapX⟩
  · exact (hx0z hz).elim
  obtain ⟨xSlot0, restEx, rfl⟩ : ∃ sl rest', exs = (vc, sl) :: rest' := by
    cases exs with
    | nil => simp at hmapX
    | cons p rest' =>
      cases p with
      | mk c sl =>
        simp only [List.map_cons, List.cons.injEq] at hmapX
        exact ⟨sl, rest', by rw [hmapX.1]⟩
  rw [from_word_eqA, bind_ok]
  obtain ⟨vm, hvmOk, hvmEq, hvmRange⟩ := spec_ex_fd (WP.spec_and (mask_vmA rt (rightsWA a1)) (vm_rangeA rt (rightsWA a1)))
  rw [hvmOk, bind_ok]
  have hvmSpec : vmRightsOfA vm = maskVmRights (vmRightsOfA rt) (dataToRights a1.bv) := by
    rw [hvmEq, rightsW_specA]
  have hslotCap : obj.Slot.cap st x0 s = ok (capAtA (L.mem s) x0) := by
    rw [capAtA_eq, capA_eq]
  rw [hslotCap, bind_ok]
  obtain ⟨hwfX, habsX⟩ := hrelX
  -- Case split on vcap = capAtA (L.mem s) x0
  cases hvc : capAtA (L.mem s) x0 with
  | Ept p1 lvl1 mp1 asid1 va1 =>
    rw [hvc] at hwfX habsX
    obtain ⟨hlvl, h16⟩ := hwfX
    have hl0 : lvl1 = 0#u64 := UScalar.eq_of_val_eq hlvl
    subst hl0
    have hvcEq : vc = extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1) := by
      rw [← habsX]; rfl
    subst hvcEq
    simp only [bind_ok, ↓reduceIte]
    refine WP.spec_bind (ept_rootA E.j.1.vs hX p1 asid1 va1 1#u64 mp1 (lt_of_lt_of_eq h16 (by norm_num))) fun r hr => ?_
    have hD_s2 : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageMap)
        ((a0 :: a1 :: a2 :: restA).map UScalar.bv) xSlot cte
        (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
        ((extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1), xSlot0) :: restEx)).run σ =
      (NonDetE.liftME Fl4ArchInvocation.extVSpace
        (decodeS2PageMap (Z := Unit) cte
          (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
          (extRootCapA .stage2 (specPtr p1) (asidDataA mp1 asid1)) a0.bv a1.bv a2.bv)).run σ := by
      cases e <;> (
        unfold fl4ArchDecodeInvocation
        simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
          show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
          isPageFlush_pgMapA,
          List.map_cons, List.length_cons, gt_iff_lt, Nat.zero_lt_succ,
          show 2 < restA.length + 1 + 1 + 1 by omega, and_self, ↓reduceIte, Bool.false_eq_true,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Fl4SpecA64.the, extRootCapA, absFrameE]; rfl)
    rcases r with ⟨root, asid'⟩ | err
    · obtain ⟨⟨rfl, rfl⟩, hrX, ha1nz, hchk⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hactR := activeS2RootA_of_vspaceForAsid E.j.1.vs hrX
        (vspaceForAsid_of_checkExtRootA (by decide) hchk)
      cases e
      · cases mp
        · have hz : asid = 0#u64 := UScalar.eq_of_val_eq (hmz0 rfl)
          subst hz
          change (if (0#u64 != 0#u64) = true then _ else _) ⦃ _ ⦄
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact s2_map_frame_jA K E RS hTO hEO hK hT hIpa hTr hnul cte hab hos fp rt 0#u64 va sz dev false false
            hcap FP rfl p1 asid1 a0 vm a2 hrX hactR ha1nz h16 hvmRange hvmSpec (by
              rw [hD_s2]; unfold decodeS2PageMap absFrameE
              exact run_liftME_congrA ((run_bind_okA hchk _).trans
                (run_bind_okA (by simp [mapDataA, NonDetE.whenE]; rfl) _)))
        · have hnz : asid ≠ 0#u64 := hmz1 rfl
          change (if (asid != 0#u64) = true then _ else _) ⦃ _ ⦄
          rw [if_pos (bne_iff_ne.2 hnz), if_neg Bool.false_ne_true, error.invalid_cap, bind_ok]
          refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
          rw [hD_s2]; unfold decodeS2PageMap absFrameE
          exact run_liftME_errA ((run_bind_okA hchk _).trans (run_bind_errorA (by
            simp only [mapDataA, NonDetE.whenE, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
              NonDetE.throwError]; rfl) _))
      · have hmp1 : mp = true := hemp1 rfl
        subst hmp1
        have hnz : asid ≠ 0#u64 := hmz1 rfl
        change (if (asid != 0#u64) = true then _ else _) ⦃ _ ⦄
        rw [if_pos (bne_iff_ne.2 hnz), if_pos rfl]
        exact s2_map_frame_jA K E RS hTO hEO hK hT hIpa hTr hnul cte hab hos fp rt asid va sz dev true true
          hcap FP rfl p1 asid1 a0 vm a2 hrX hactR ha1nz h16 hvmRange hvmSpec (by
            rw [hD_s2]; unfold decodeS2PageMap absFrameE
            exact run_liftME_congrA (run_bind_okA hchk _))
    · obtain ⟨e', he', hrel⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok, WP.spec_ok]
      refine ⟨rfl, rfl, e', ?_, hrel⟩
      rw [hD_s2]
      cases e <;> (unfold decodeS2PageMap absFrameE; exact run_liftME_errA (run_bind_errorA he' _))
  | HighVSpace p1 mp1 asid1 =>
    rw [hvc] at hwfX habsX
    have hvcEq : vc = extRootCapA .high (specPtr p1) (asidDataA mp1 asid1) := by rw [← habsX]; rfl
    subst hvcEq
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    cases e
    · have hD_hi : (fl4ArchDecodeInvocation (Z := Unit) calling (archL .armPageMap)
          ((a0 :: a1 :: a2 :: restA).map UScalar.bv) xSlot cte
          (absFrameE false (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
          ((extRootCapA .high (specPtr p1) (asidDataA mp1 asid1), xSlot0) :: restEx)).run σ =
        (NonDetE.liftME Fl4ArchInvocation.extVSpace
          (decodeHighPageMap (Z := Unit) cte
            (.frameCap (specPtr fp) (vmRightsOfA rt) (frameSizeOfA sz) dev (mapDataA mp asid va))
            (extRootCapA .high (specPtr p1) (asidDataA mp1 asid1)) a0.bv a1.bv a2.bv)).run σ := by
        unfold fl4ArchDecodeInvocation
        simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
          show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
          isPageFlush_pgMapA,
          List.map_cons, List.length_cons, gt_iff_lt, Nat.zero_lt_succ,
          show 2 < restA.length + 1 + 1 + 1 by omega, and_self, ↓reduceIte, Bool.false_eq_true,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Fl4SpecA64.the, extRootCapA, absFrameE]; rfl
      cases mp
      · have hz : asid = 0#u64 := UScalar.eq_of_val_eq (hmz0 rfl)
        subst hz
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact hi_map_frame_jA K E RS hTO hEO hK hT hTr hnul cte hab hos fp rt 0#u64 va sz dev false
          hcap FP p1 asid1 mp1 hwfX a0 a1 vm a2 hvmSpec hD_hi
      · have hnz : asid ≠ 0#u64 := hmz1 rfl
        rw [if_pos (bne_iff_ne.2 hnz), if_neg Bool.false_ne_true]
        exact hi_map_frame_jA K E RS hTO hEO hK hT hTr hnul cte hab hos fp rt asid va sz dev true
          hcap FP p1 asid1 mp1 hwfX a0 a1 vm a2 hvmSpec hD_hi
    · have hmp1 : mp = true := hemp1 rfl
      subst hmp1
      have hnz : asid ≠ 0#u64 := hmz1 rfl
      rw [if_pos (bne_iff_ne.2 hnz), if_pos rfl, error.invalid_cap, bind_ok]
      refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
      unfold fl4ArchDecodeInvocation
      simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
        show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
        isPageFlush_pgMapA,
        List.map_cons, List.length_cons, gt_iff_lt, Nat.zero_lt_succ,
        show 2 < restA.length + 1 + 1 + 1 by omega, and_self, ↓reduceIte, Bool.false_eq_true,
        List.getElem?_cons_zero, Fl4SpecA64.the, extRootCapA, absFrameE, NonDetE.throwError]
      rfl
  | _ =>
    -- Here e must be true (otherwise hS1 would have held)
    have he1 : e = true := by
      cases e with
      | true => rfl
      | false =>
        exfalso
        exact hS1 ⟨rfl, (fun _ _ _ _ _ h => by rw [hvc] at h; cases h), (fun _ _ _ h => by rw [hvc] at h; cases h)⟩
    subst he1
    have hmp1 : mp = true := hemp1 rfl
    subst hmp1
    have hnz : asid ≠ 0#u64 := hmz1 rfl
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bne_iff_ne.2 hnz, error.invalid_cap]
    refine (WP.spec_ok _).2 ⟨rfl, rfl, .invalidCapability 1, ?_, Or.inr ⟨1#u64, rfl, rfl⟩⟩
    have hnotS2 : ∀ q a', vc ≠ .archObjectCap (.ext (.stage2VSpaceCap q a')) := by
      rw [hvc] at habsX
      intro q a' h; subst h
      simp only [CapEqA] at habsX
      first
      | (split at habsX <;> simp [absCapA, absFrameE] at habsX)
      | (simp only [absCapA, absFrameE] at habsX; first | cases habsX | (split at habsX <;> cases habsX))
    unfold fl4ArchDecodeInvocation
    simp only [show archL .armPageMap ≠ .ext .armPageDeriveSubframe by decide,
      show archL .armPageMap ≠ .ext .armPageTestAndClearAccessed by decide,
      isPageFlush_pgMapA,
      List.map_cons, List.length_cons, gt_iff_lt, Nat.zero_lt_succ,
      show 2 < restA.length + 1 + 1 + 1 by omega, and_self, ↓reduceIte, Bool.false_eq_true,
      List.getElem?_cons_zero, Fl4SpecA64.the, absFrameE]
    cases hvc' : vc with
    | archObjectCap ac =>
      cases ac with
      | ext ex' =>
        cases ex' with
        | stage2VSpaceCap q a' => exact (hnotS2 q a' hvc').elim
        | _ => rfl
      | _ => rfl
    | _ => rfl

end pageMapAll

end
end Fl4ProofsA64.P3
