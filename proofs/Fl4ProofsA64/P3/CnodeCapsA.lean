/-
P3 (aarch64, A64-P3 S3 gen 9, ruling 13:20Z item 1): **the cap transformations of CNode Copy, Mint, Move and Mutate
against the AArch64 spec's** — the A64 twin of x86's `P3/CnodeCaps`.

* `Rights::from_word` is l4v `data_to_rights` (`rightsW_specA`);
* `mask_cap_rights` is l4v `mask_cap` (`mask_relA`; the frame rights through `mask_vm_rights` / `validate_vm_rights`,
  `acap_rights_update` of AArch64's `FrameCap`), and `mask_cap` with all rights is the identity on related caps
  (`maskCap_allA`);
* `update_cap_data` is l4v `update_cap_data` (`update_relA`): badges for unbadged endpoint / notification caps
  (`badge_bits = 64`), guard and guard size for CNode caps (AArch64 `cnode_padding_bits = 0`, the guard the next 58
  bits); no AArch64 cap carries data (`arch_update_cap_data` only touches SMC caps, which `absCapA` never makes);
* `derive_cap` is l4v `derive_cap` (`derive_relA`; AArch64 `arch_derive_cap`: a frame cap loses its mapping, an
  unmapped page-table / VSpace-root cap and (FL4 hook, `Ext`) an unassigned Stage-2 / `ArmHighVSpace` cap cannot be
  derived), for an untyped cap under the explicit hypothesis that FL4's `ensure_no_children` decides the spec's
  `∃ c, cdt c = some slot` (`NoChildrenRelA`, x86 `NoChildrenRel`).

Each FL4 result stays `CapWfA`, `EncWf` and `CapValidA`, keeps the source's badge kind (`SameBadgeKindA`) and
(gen 9, for `cap_insert_dA`'s `hsh`) its shape (`shapeA`), as `cap_insert_dA` / `cap_move_jA` need.

Case hypotheses only (`NoChildrenRelA` for untyped sources); no named premise. New module.
-/
import Fl4ProofsA64.P3.CnodeSpecA
import Fl4ProofsA64.P3.InsDisA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

/-! ## Rights -/

/-- `Rights::from_word w` (x86 `rightsW`). -/
def rightsWA (w : U64) : capability.Rights :=
  { write := (w &&& 1#u64) != 0#u64, read := (w &&& 2#u64) != 0#u64,
    grant := (w &&& 4#u64) != 0#u64, grant_reply := (w &&& 8#u64) != 0#u64 }

theorem from_word_eqA (w : U64) : capability.Rights.from_word w = ok (rightsWA w) := by
  simp [capability.Rights.from_word, rightsWA, lift]

theorem and_pow_neA (w : U64) (k : Nat) (hk : k < 64) (c : U64) (hc : c.bv = BitVec.twoPow 64 k) :
    ((w &&& c) != 0#u64) = w.bv.getLsbD k := by
  have : (w &&& c).bv = w.bv &&& BitVec.twoPow 64 k := by rw [← hc]; rfl
  have h2 : BitVec.twoPow 64 k ≠ 0#64 := by
    intro h; have := congrArg (fun x => x.getLsbD k) h
    simp only [BitVec.getLsbD_twoPow, BitVec.getLsbD_zero] at this
    simp [hk] at this
  rw [BitVec.and_twoPow] at this
  cases hb : w.bv.getLsbD k
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
    simp [bne_iff_ne, ne_eq, UScalar.eq_equiv_bv_eq, this]
  · simp only [hb, ↓reduceIte] at this
    have h3 : (w &&& c) ≠ 0#u64 := by
      intro e; rw [UScalar.eq_equiv_bv_eq, this] at e; exact h2 e
    simpa [bne_iff_ne] using h3

/-- `data_to_rights` of a word: its low four bits. -/
theorem dataToRights_eqA (w : BitVec 64) :
    Fl4SpecA64.dataToRights w = rightsOfA (w.getLsbD 0) (w.getLsbD 1) (w.getLsbD 2) (w.getLsbD 3) := by
  ext x; cases x <;> simp [Fl4SpecA64.dataToRights, rightsOfA, Fl4SpecA64.dataTo16, BitVec.getLsbD_setWidth]

theorem rightsW_specA (w : U64) :
    rightsOfA (rightsWA w).write (rightsWA w).read (rightsWA w).grant (rightsWA w).grant_reply =
      Fl4SpecA64.dataToRights w.bv := by
  rw [dataToRights_eqA]
  simp only [rightsWA]
  rw [and_pow_neA w 0 (by decide) _ (by decide), and_pow_neA w 1 (by decide) _ (by decide),
    and_pow_neA w 2 (by decide) _ (by decide), and_pow_neA w 3 (by decide) _ (by decide)]

/-! ## `mask_cap_rights` -/

theorem rightsOf_interA (a b c d a' b' c' d' : Bool) :
    rightsOfA a b c d ∩ rightsOfA a' b' c' d' = rightsOfA (a && a') (b && b') (c && c') (d && d') := by
  ext x; cases x <;> simp [rightsOfA]

theorem rightsOf_ntfnA (a b c d : Bool) :
    rightsOfA a b c d \ {.allowGrant, .allowGrantReply} = rightsOfA a b false false := by
  ext x; cases x <;> simp [rightsOfA]

theorem replyRights_maskA (g a b c d : Bool) :
    (replyRightsA g ∩ rightsOfA a b c d) \ {.allowRead, .allowGrantReply} ∪ {.allowWrite} =
      replyRightsA (g && c) := by
  ext x; cases g <;> cases c <;> cases x <;> simp [replyRightsA, rightsOfA]

theorem vm_maskA (v : U64) (hv : 1 ≤ v.val ∧ v.val ≤ 3) (r : capability.Rights) :
    ∃ m, capability.mask_vm_rights v r = ok m ∧ 1 ≤ m.val ∧ m.val ≤ 3 ∧
      vmRightsOfA m = Fl4SpecA64.validateVmRights (vmRightsOfA v ∩ rightsOfA r.write r.read r.grant r.grant_reply) := by
  have h3 : v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by omega
  have e1 : capability.VM_KERNEL_ONLY = 1#u64 := by simp [capability.VM_KERNEL_ONLY]
  have e2 : capability.VM_READ_ONLY = 2#u64 := by simp [capability.VM_READ_ONLY]
  have e3 : capability.VM_READ_WRITE = 3#u64 := by simp [capability.VM_READ_WRITE]
  have hv' : v = 1#u64 ∨ v = 2#u64 ∨ v = 3#u64 := by
    rcases h3 with h | h | h <;> [left; (right; left); (right; right)] <;> (apply UScalar.eq_of_val_eq; simpa using h)
  unfold capability.mask_vm_rights
  rw [e1, e2, e3]
  rcases hv' with rfl | rfl | rfl <;> cases hr : r.read <;> cases hw : r.write <;>
    simp [vmRightsOfA, Fl4SpecA64.validateVmRights, Fl4SpecA64.vmReadWrite, Fl4SpecA64.vmReadOnly,
      Fl4SpecA64.vmKernelOnly, rightsOfA, hr, hw]

/-- **`mask_cap_rights r` is l4v `mask_cap`** with the rights of `r` (x86 `mask_rel`; gen 9: and keeps the shape). -/
theorem mask_relA (r : capability.Rights) (c : capability.Cap) (hc : CapWfA c) :
    ∃ c', capability.mask_cap_rights r c = ok c' ∧ CapWfA c' ∧
      absCapA c' = Fl4SpecA64.maskCap (rightsOfA r.write r.read r.grant r.grant_reply) (absCapA c) ∧
      (CapRt.EncWf c → CapRt.EncWf c') ∧ (∀ th, CapValidA th c → CapValidA th c') ∧ SameBadgeKindA c' c ∧
      shapeA c' = shapeA c ∧ (c' = .Null ↔ c = .Null) := by
  cases c
  case Frame p sz v dev m ept asid va =>
    obtain ⟨hv1, hv3, ha, hov⟩ := hc
    obtain ⟨mv, hm, h1, h2, hmv⟩ := vm_maskA v ⟨hv1, hv3⟩ r
    refine ⟨.Frame p sz mv dev m ept asid va, by simp [capability.mask_cap_rights, hm],
      ⟨h1, h2, ha, hov⟩, ?_, ?_, fun _ h => h, trivial, by simp [shapeA], by simp⟩
    · cases ept <;> simp [absCapA, absFrameE, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate,
        Fl4SpecA64.acapRightsUpdate, Fl4SpecA64.ArchCap.acapRights, hmv]
    · intro h
      cases ept <;> (simp only [CapRt.EncWf] at h ⊢; obtain ⟨a, b, c, d⟩ := h; exact ⟨a, by omega, c, d⟩)
  case Endpoint p b s rc g gr =>
    refine ⟨.Endpoint p b (s && r.write) (rc && r.read) (g && r.grant) (gr && r.grant_reply), ?_, trivial, ?_,
      fun h => h, fun _ h => h, trivial, by simp [shapeA], by simp⟩
    · cases s <;> cases rc <;> cases g <;> cases gr <;> simp [capability.mask_cap_rights]
    · simp [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate, rightsOf_interA]
  case Notification p b s rc =>
    refine ⟨.Notification p b (s && r.write) (rc && r.read), ?_, trivial, ?_,
      fun h => h, fun _ h => h, trivial, by simp [shapeA], by simp⟩
    · cases s <;> cases rc <;> simp [capability.mask_cap_rights]
    · simp [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate, rightsOf_interA,
        rightsOf_ntfnA]
  case Reply p g =>
    refine ⟨.Reply p (g && r.grant), ?_, trivial, ?_, fun h => h, fun _ h => h, trivial, by simp [shapeA], by simp⟩
    · cases g <;> simp [capability.mask_cap_rights]
    · simp only [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate, replyRights_maskA]
  all_goals
    refine ⟨_, rfl, hc, ?_, fun h => h, fun _ h => h, by simp [SameBadgeKindA], rfl, Iff.rfl⟩
    simp [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.acapRightsUpdate]

/-- With all rights, `mask_cap` leaves a related cap alone (Move, Mutate; x86 `maskCap_all`). -/
theorem maskCap_allA (c : capability.Cap) (hc : CapWfA c) :
    Fl4SpecA64.maskCap Fl4SpecA64.allRights (absCapA c) = absCapA c := by
  cases c
  case Frame p sz v dev m ept asid va =>
    have h3 : v.val = 1 ∨ v.val = 2 ∨ v.val = 3 := by obtain ⟨h1, h2, -⟩ := hc; omega
    cases ept <;>
    simp only [absCapA, absFrameE, Bool.false_eq_true, ↓reduceIte, Fl4SpecA64.maskCap, Fl4SpecA64.capRights,
      Fl4SpecA64.capRightsUpdate, Fl4SpecA64.acapRightsUpdate, Fl4SpecA64.ArchCap.acapRights,
      Fl4SpecA64.ExtArchCap.rights, Fl4SpecA64.ExtArchCap.rightsUpdate, Fl4SpecA64.allRights, Set.inter_univ] <;>
    rcases h3 with h | h | h <;>
      simp [vmRightsOfA, h, Fl4SpecA64.validateVmRights, Fl4SpecA64.vmReadWrite, Fl4SpecA64.vmReadOnly,
        Fl4SpecA64.vmKernelOnly]
  case Notification p b s r =>
    simp only [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.allRights,
      Set.inter_univ, rightsOf_ntfnA]
  case Reply p g =>
    simp only [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate, Fl4SpecA64.allRights,
      Set.inter_univ]
    congr 1; ext x; cases g <;> cases x <;> simp [replyRightsA]
  all_goals simp [absCapA, Fl4SpecA64.maskCap, Fl4SpecA64.capRights, Fl4SpecA64.capRightsUpdate,
    Fl4SpecA64.acapRightsUpdate, Fl4SpecA64.allRights]

/-! ## `update_cap_data` -/

theorem objects_mask_eqA (b : U64) : objects.mask b = cspace.mask b := rfl

theorem cap_is_null_nullA : capability.Cap.is_null .Null = ok true := rfl
theorem cap_is_null_neA {c : capability.Cap} (h : c ≠ .Null) : capability.Cap.is_null c = ok false := by
  cases c <;> simp_all <;> rfl

theorem spec_existsA {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ r => P r ⦄) : ∃ v, m = ok v ∧ P v := by
  revert h; cases m <;> simp [WP.spec_vis, WP.spec_div, WP.spec_ok]

theorem shr_eqA (x : U64) (k : I32) (h0 : 0 ≤ k.val) (h : k.val < 64) : x >>> k = ok ⟨x.bv >>> k.toNat⟩ := by
  have hk : k.toNat < 64 := by scalar_tac
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, h0, UScalar.shiftRight, ite_true]
  simp [hk, BitVec.ushiftRight_eq]

theorem spec_mask_andA (x : BitVec 64) (n : Nat) (hn : n < 64) :
    (x &&& (Fl4SpecA64.mask n : BitVec 64)).toNat = x.toNat % 2 ^ n := by
  have hp : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have hm : (Fl4SpecA64.mask n : BitVec 64).toNat = 2 ^ n - 1 := by
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [Fl4SpecA64.mask]
    rw [BitVec.toNat_sub, Nat.one_shiftLeft]
    simp; omega
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem spec_mask_64A (x : BitVec 64) : x &&& (Fl4SpecA64.mask 64 : BitVec 64) = x := by
  have : (Fl4SpecA64.mask 64 : BitVec 64) = BitVec.allOnes 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Fl4SpecA64.mask]
  rw [this, BitVec.and_allOnes]

/-- The spec's `update_cap_data` on a CNode cap (x86 `update_cnode_spec`; AArch64 `cnode_padding_bits = 0`). -/
theorem update_cnode_specA (pr : Bool) (w : U64) (p : BitVec 64) (r : Nat) (gd : List Bool) :
    Fl4SpecA64.updateCapData pr w.bv (.cnodeCap p r gd) =
      if w.val % 64 + r > 64 then .nullCap else .cnodeCap p r (bitsOfA (w.val / 64) (w.val % 64)) := by
  have hsG : ((w.bv >>> 0) &&& (Fl4SpecA64.mask 6 : BitVec 64)).toNat = w.val % 64 := by
    rw [spec_mask_andA _ _ (by decide)]; simp
  have h58 : ((w.bv >>> 6) &&& (Fl4SpecA64.mask 58 : BitVec 64)).toNat = w.val / 64 := by
    rw [spec_mask_andA _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    apply Nat.mod_eq_of_lt
    have := w.hBounds; simp [U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at this ⊢; omega
  simp only [Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap,
    Fl4SpecA64.theCnodeCap, Fl4SpecA64.updateCnodeCapData, Fl4SpecA64.cnodePaddingBits,
    Fl4SpecA64.cnodeGuardSizeBits, Fl4SpecA64.wordBits, Fl4SpecA64.unat, Bool.false_eq_true, ↓reduceIte,
    Nat.zero_add, hsG]
  have hl : w.val % 64 ≤ 64 := by omega
  rw [toBl_dropA _ _ hl, h58]

/-- **`update_cap_data preserve w` is l4v `update_cap_data preserve w`** (x86 `update_rel`; gen 9: a non-null
result keeps the shape). -/
theorem update_relA (pr : Bool) (w : U64) (c : capability.Cap) (hc : CapWfA c) (he : CapRt.EncWf c) :
    ∃ c', objects.update_cap_data pr w c = ok c' ∧ CapWfA c' ∧
      absCapA c' = Fl4SpecA64.updateCapData pr w.bv (absCapA c) ∧ CapRt.EncWf c' ∧
      (∀ th, CapValidA th c → CapValidA th c') ∧ SameBadgeKindA c' c ∧ (c' ≠ .Null → shapeA c' = shapeA c) := by
  cases c
  case Endpoint p b s r g gr =>
    by_cases hp : pr
    · subst hp
      exact ⟨.Null, rfl, trivial, by simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap], trivial,
        fun _ _ => trivial, trivial, fun h => absurd rfl h⟩
    · by_cases hb : b = 0#u64
      · refine ⟨.Endpoint p w s r g gr, by simp [objects.update_cap_data, hp, hb], trivial, ?_, he,
          fun _ h => h, trivial, fun _ => by simp [shapeA]⟩
        have : b.bv = 0#64 := by rw [hb]; rfl
        simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.capEpBadge, Fl4SpecA64.badgeUpdate,
          this, hp, Fl4SpecA64.badgeBits, spec_mask_64A]
      · refine ⟨.Null, by simp [objects.update_cap_data, hp, hb], trivial, ?_, trivial, fun _ _ => trivial,
          trivial, fun h => absurd rfl h⟩
        have : b.bv ≠ 0#64 := by intro e; exact hb (UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat e))
        simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.capEpBadge, this]
  case Notification p b s r =>
    by_cases hp : pr
    · subst hp
      exact ⟨.Null, rfl, trivial, by simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap,
        Fl4SpecA64.isNtfnCap], trivial, fun _ _ => trivial, trivial, fun h => absurd rfl h⟩
    · by_cases hb : b = 0#u64
      · refine ⟨.Notification p w s r, by simp [objects.update_cap_data, hp, hb], trivial, ?_, he,
          fun _ h => h, trivial, fun _ => by simp [shapeA]⟩
        have : b.bv = 0#64 := by rw [hb]; rfl
        simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.capEpBadge,
          Fl4SpecA64.badgeUpdate, this, hp, Fl4SpecA64.badgeBits, spec_mask_64A]
      · refine ⟨.Null, by simp [objects.update_cap_data, hp, hb], trivial, ?_, trivial, fun _ _ => trivial,
          trivial, fun h => absurd rfl h⟩
        have : b.bv ≠ 0#64 := by intro e; exact hb (UScalar.eq_of_val_eq (by simpa using congrArg BitVec.toNat e))
        simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.capEpBadge,
          this]
  case CNode ptr radix gs g =>
    obtain ⟨hr, hgs, hg⟩ := hc
    obtain ⟨hcan, -, -, hg58⟩ := he
    have hG : (w &&& 63#u64).val = w.val % 64 := by
      simp; exact Nat.and_two_pow_sub_one_eq_mod w.val 6
    have hGl : (w &&& 63#u64).val < 64 := by rw [hG]; omega
    have hsum : (core.num.U64.wrapping_add (w &&& 63#u64) radix).val = w.val % 64 + radix.val := by
      rw [core.num.U64.wrapping_add_val_eq, hG]; simp [U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits]; omega
    have hspec := update_cnode_specA pr w (specPtr ptr) radix.val (bitsOfA g.val gs.val)
    unfold objects.update_cap_data
    simp only [lift, bind_ok, absCapA]
    rw [hspec]
    by_cases hgt : w.val % 64 + radix.val > 64
    · have : core.num.U64.wrapping_add (w &&& 63#u64) radix > 64#u64 := by scalar_tac
      simp only [this, ↓reduceIte, hgt]
      exact ⟨.Null, rfl, trivial, rfl, trivial, fun _ _ => trivial, trivial, fun h => absurd rfl h⟩
    · have : ¬ core.num.U64.wrapping_add (w &&& 63#u64) radix > 64#u64 := by scalar_tac
      simp only [this, ↓reduceIte, hgt]
      rw [shr_eqA _ _ (by decide) (by decide), objects_mask_eqA]
      simp only [bind_ok]
      obtain ⟨m, hm1, hm2⟩ := spec_existsA (mask_specA (w &&& 63#u64) hGl)
      rw [hm1]; simp only [bind_ok]
      have hgv : ((⟨w.bv >>> 6⟩ : U64) &&& m).val = (w.val / 64) % 2 ^ (w.val % 64) := by
        have : ((⟨w.bv >>> 6⟩ : U64) &&& m).val = (w.bv >>> 6).toNat &&& m.val := by
          show ((w.bv >>> 6) &&& m.bv).toNat = _
          rw [BitVec.toNat_and]; rfl
        rw [this, hm2, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hG]
        simp
      refine ⟨.CNode ptr radix (w &&& 63#u64) (⟨w.bv >>> 6⟩ &&& m), rfl, ⟨hr, hGl, ?_⟩, ?_, ⟨hcan, hr, hGl, ?_⟩,
        fun _ h => h, trivial, fun _ => by simp [shapeA]⟩
      · rw [hgv, hG]; exact Nat.mod_lt _ (by positivity)
      · have e : bitsOfA (w.val / 64 % 2 ^ (w.val % 64)) (w.val % 64) = bitsOfA (w.val / 64) (w.val % 64) :=
          (bitsOfA_eq_iff _ _ _).2 (Nat.mod_mod _ _)
        simp only [absCapA, hgv, hG, e]
      · rw [hgv]
        have := w.hBounds; simp [U64.size_def, UScalarTy.U64_numBits_eq, U64.numBits] at this
        have : w.val / 64 < 2 ^ 58 := by omega
        exact lt_of_le_of_lt (Nat.mod_le _ _) this
  all_goals
    refine ⟨_, rfl, hc, ?_, he, fun _ h => h, by simp [SameBadgeKindA], fun _ => rfl⟩
    try (simp only [absCapA, absFrameE]; split_ifs)
    all_goals simp [absCapA, Fl4SpecA64.updateCapData, Fl4SpecA64.isEpCap, Fl4SpecA64.isNtfnCap, Fl4SpecA64.isCnodeCap,
      Fl4SpecA64.isArchCap, Fl4SpecA64.archUpdateCapData, Fl4SpecA64.Cap.theArchCap, Fl4SpecA64.ArchCap.isSMCCap]

/-! ## `derive_cap` -/

/-- FL4's `derive_cap` outcome against the spec's (x86 `DeriveRel`; gen 9: with the shape). -/
def DeriveRelA (c : capability.Cap) : core.result.Result capability.Cap error.Exc →
    Except Fl4SpecA64.SyscallError Fl4SpecA64.Cap → Prop
  | .Ok c', .ok a => CapWfA c' ∧ absCapA c' = a ∧ CapRt.EncWf c' ∧ (∀ th, CapValidA th c → CapValidA th c') ∧
      SameBadgeKindA c' c ∧ (c' ≠ .Null → shapeA c' = shapeA c)
  | .Err e, .error e' => SysErrRelA e e'
  | _, _ => False

section
variable {S : Type} {st : machine.Store S}

/-- **Hypothesis** (an MDB fact, not proved here; x86 `NoChildrenRel`): at slot `slot`, FL4's `ensure_no_children`
decides whether the spec's `cdt` has a child of `sl`. -/
def NoChildrenRelA (s : S) (σ : Fl4SpecA64.State Unit) (slot : obj.Slot) (sl : Fl4SpecA64.CslotPtr) : Prop :=
  cdt.ensure_no_children st s slot =
    ok (if ∃ x, σ.cdt x = some sl then .Err (.Sys .RevokeFirst) else .Ok ())

theorem ensureNoChildren_runA (σ : Fl4SpecA64.State Unit) (sl : Fl4SpecA64.CslotPtr) :
    (Fl4SpecA64.ensureNoChildren (Z := Unit) sl).run σ =
      ({(if ∃ x, σ.cdt x = some sl then .error .revokeFirst else .ok (), σ)}, False) := by
  unfold Fl4SpecA64.ensureNoChildren
  rw [run_bind_okA (run_liftEA (m := Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.cdt) (s := σ) rfl)]
  by_cases h : ∃ x, σ.cdt x = some sl
  · simp only [Fl4Spec.NonDetE.whenE, h, ↓reduceIte]; rfl
  · simp only [Fl4Spec.NonDetE.whenE, h, ↓reduceIte]; rfl

/-- **`derive_cap` is l4v `derive_cap`** (x86 `derive_rel`); for an untyped cap under `NoChildrenRelA`. Neither
changes the state. -/
theorem derive_relA (s : S) (σ : Fl4SpecA64.State Unit) (slot : obj.Slot) (sl : Fl4SpecA64.CslotPtr)
    (c : capability.Cap) (hc : CapWfA c) (he : CapRt.EncWf c)
    (hnc : (match c with | .Untyped .. => True | _ => False) → NoChildrenRelA (st := st) s σ slot sl) :
    ∃ r, objects.derive_cap st s slot c = ok r ∧ ∃ r',
      (Fl4SpecA64.deriveCap (Z := Unit) sl (absCapA c)).run σ = ({(r', σ)}, False) ∧ DeriveRelA c r r' := by
  cases c
  case Untyped p sb fi dev =>
    have h := hnc trivial
    unfold objects.derive_cap
    rw [h]
    simp only [bind_ok, absCapA, Fl4SpecA64.deriveCap]
    rw [ExceptT.run_bind, nd_bind_singleA (ensureNoChildren_runA σ sl)]
    by_cases hx : ∃ x, σ.cdt x = some sl
    · simp only [hx, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
        core.convert.FromSame.from]
      exact ⟨.Err (.Sys .RevokeFirst), by simp, _, rfl, show SysErrRelA (.Sys .RevokeFirst) .revokeFirst from trivial⟩
    · simp only [hx, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, trivial, fun _ => rfl⟩
  case Frame p sz v dev m ept asid va =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    cases ept <;> refine ⟨_, rfl, _, rfl, ?_⟩ <;>
      refine ⟨⟨h1, h2, by simp, h4⟩, ?_, ?_, fun _ _ => by simp [CapValidA], trivial, fun _ => by simp [shapeA]⟩
    · simp [absCapA, absFrameE, mapDataA]
    · simp only [CapRt.EncWf] at he ⊢; obtain ⟨a, b, -, -⟩ := he; exact ⟨a, b, by simp, Or.inl fun j hj _ => by simp⟩
    · simp [absCapA, absFrameE, mapDataA]
    · simp only [CapRt.EncWf] at he ⊢; obtain ⟨a, b, -, -⟩ := he; exact ⟨a, b, by simp, Or.inl fun j hj _ => by simp⟩
  case PageTable p m asid va =>
    cases m
    · exact ⟨_, rfl, _, rfl, trivial⟩
    · exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, trivial, fun _ => rfl⟩
  case Pml4 p m asid =>
    cases m
    · exact ⟨_, rfl, _, rfl, trivial⟩
    · exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, trivial, fun _ => rfl⟩
  case Ept p level m asid va =>
    cases m
    · exact ⟨_, rfl, _, rfl, trivial⟩
    · exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, trivial, fun _ => rfl⟩
  case HighVSpace p m asid =>
    cases m
    · exact ⟨_, rfl, _, rfl, trivial⟩
    · exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, trivial, fun _ => rfl⟩
  case PageDirectory => exact hc.elim
  case Pdpt => exact hc.elim
  case IoPortControl => exact hc.elim
  case TdxControl => exact hc.elim
  case IoPort => exact hc.elim
  case IrqControl => exact ⟨_, rfl, _, rfl, trivial, rfl, trivial, fun _ _ => trivial, trivial, fun h => absurd rfl h⟩
  case Zombie => exact ⟨_, rfl, _, rfl, trivial, rfl, trivial, fun _ _ => trivial, trivial, fun h => absurd rfl h⟩
  all_goals exact ⟨_, rfl, _, rfl, hc, rfl, he, fun _ h => h, by simp [SameBadgeKindA], fun _ => rfl⟩

end

end

end Fl4ProofsA64.P3
