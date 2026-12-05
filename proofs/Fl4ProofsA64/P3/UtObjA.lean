/-
P3 (aarch64, A64-P3 Untyped W3/W4 leaves): **the witnesses of a retyped object**, each from FL4's words alone (zeroed
memory) against the spec's default object, with no dependency on the joint record or the ghost heap.

* **`create_object_pureA`**: for every type but the TCB, the VCPU and the HighVSpace, `objects::create_object` writes
  nothing and returns `newCapA`.
* **`utNewCap_relA`**: FL4's new cap represents l4v's `default_cap`, for all fifteen types (`UtDefault` below).
* **`ut_epRelA`**, **`ut_ntfnRelA`**, **`ut_replyRelA`**, **`ut_cnodeSlotsA`**: zeroed endpoint, notification, reply
  and CNode words against the default objects.
* **`ut_ptEntriesA`**, **`ut_s2EntriesA`**: zeroed table words against all-invalid Stage-1 / Stage-2 entries.

No named premise. Hypotheses: the words are zero; an untyped's or a frame's range does not wrap under `specPtr`
(`SpNoOvA`, from placement). New definitions and lemmas only.
-/
import Fl4ProofsA64.P3.UtSpecA
import Fl4ProofsA64.P3.NtfnRelA
import Fl4ProofsA64.P3.EpRelA
import Fl4ProofsA64.P3.ExtVsDefA
import Fl4ProofsA64.P1.MdbTreeL
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4Spec Fl4SpecA64
  Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## Caps -/

/-- The types whose new cap's range must not wrap under `specPtr`: untyped and the three frames. -/
def utRangedA (n : Nat) : Prop := n = 0 ∨ n = 7 ∨ n = 9 ∨ n = 10

/-- **FL4's new cap represents l4v's `default_cap`**, for every type the decode lets through. -/
theorem utNewCap_relA {n : Nat} {t : Fl4SpecA64.ApiObjectType} (ht : objTypeOfA n = some t) (base us : U64)
    (dev : Bool) (hus : us.val < 64) (hcn : n = 4 → us.val ≤ 47) (hsc : n = 5 → 7 ≤ us.val)
    (hno : utRangedA n → SpNoOvA base (zOfA n us.val)) :
    CapRelA (newCapA n base us dev) (Fl4SpecA64.defaultCap t (specPtr base) us.val dev) := by
  have hn : n < 15 := (objTypeOfA_some ht us.val).1
  have hb : bitsOfA (0#u64 : U64).val (0#u64 : U64).val = [] := bitsOfA_eq_nil.2 rfl
  have huniv : rightsOfA true true true true = Set.univ := by
    ext x; cases x <;> simp [rightsOfA]
  have hrw : rightsOfA true true false false = {.allowRead, .allowWrite} := by
    ext x; cases x <;> simp [rightsOfA]
  have hvm : vmRightsOfA 3#u64 = Fl4SpecA64.vmReadWrite := by simp [vmRightsOfA]
  unfold objTypeOfA archDataToObjType at ht
  interval_cases n <;> simp at ht <;> subst ht
  · refine ⟨hno (Or.inl rfl), CapEqA.of_abs ?_⟩; rfl
  · exact ⟨trivial, CapEqA.of_abs rfl⟩
  · refine ⟨trivial, CapEqA.of_abs ?_⟩
    show Fl4SpecA64.Cap.endpointCap (specPtr base) (0#u64 : U64).bv (rightsOfA true true true true) = _
    rw [huniv]; rfl
  · refine ⟨trivial, CapEqA.of_abs ?_⟩
    show Fl4SpecA64.Cap.notificationCap (specPtr base) (0#u64 : U64).bv (rightsOfA true true false false) = _
    rw [hrw]; rfl
  · have h47 := hcn rfl
    refine ⟨?_, CapEqA.of_abs ?_⟩
    · show us.val < 64 ∧ (0#u64 : U64).val < 64 ∧ (0#u64 : U64).val < 2 ^ (0#u64 : U64).val
      exact ⟨hus, by decide, by decide⟩
    · show Fl4SpecA64.Cap.cnodeCap (specPtr base) us.val (bitsOfA (0#u64 : U64).val (0#u64 : U64).val) = _
      rw [hb]; rfl
  · refine ⟨?_, CapEqA.of_abs rfl⟩
    show Fl4SpecA64.minSchedContextBits ≤ us.val
    exact hsc rfl
  · refine ⟨trivial, CapEqA.of_abs ?_⟩
    show Fl4SpecA64.Cap.replyCap (specPtr base) (replyRightsA true) = _
    rfl
  · refine ⟨?_, CapEqA.of_abs ?_⟩
    · exact ⟨by decide, by decide, ⟨by decide, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩,
        hno (Or.inr (Or.inl rfl))⟩
    · show Fl4SpecA64.Cap.archObjectCap (absFrameE false (specPtr base) (vmRightsOfA 3#u64) _ dev _) = _
      rw [hvm]; rfl
  · refine ⟨?_, CapEqA.of_abs rfl⟩
    show (0#u64 : U64).val < 2 ^ 16
    decide
  · refine ⟨?_, CapEqA.of_abs ?_⟩
    · exact ⟨by decide, by decide, ⟨by decide, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩,
        hno (Or.inr (Or.inr (Or.inl rfl)))⟩
    · show Fl4SpecA64.Cap.archObjectCap (absFrameE false (specPtr base) (vmRightsOfA 3#u64) _ dev _) = _
      rw [hvm]; rfl
  · refine ⟨?_, CapEqA.of_abs ?_⟩
    · exact ⟨by decide, by decide, ⟨by decide, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩,
        hno (Or.inr (Or.inr (Or.inr rfl)))⟩
    · show Fl4SpecA64.Cap.archObjectCap (absFrameE false (specPtr base) (vmRightsOfA 3#u64) _ dev _) = _
      rw [hvm]; rfl
  · refine ⟨?_, CapEqA.of_abs rfl⟩
    show (0#u64 : U64).val < 2 ^ 16
    decide
  · exact ⟨trivial, CapEqA.of_abs rfl⟩
  · refine ⟨?_, CapEqA.of_abs rfl⟩
    show (0#u64 : U64).val = 0 ∧ (0#u64 : U64).val < 2 ^ 16
    exact ⟨rfl, by decide⟩
  · refine ⟨?_, CapEqA.of_abs rfl⟩
    show (0#u64 : U64).val < 2 ^ 16
    decide

section
variable {S : Type} {A : Type}

/-- **`create_object` writes nothing** for every type but the TCB (1), the VCPU (12) and the HighVSpace (14). -/
theorem create_object_pureA (st : machine.Store S) (ar : machine.Arch A) (s : S) (a : A) (nt base us : U64)
    (dev : Bool) (hn : nt.val < 15) (h1 : nt.val ≠ 1) (h12 : nt.val ≠ 12) (h14 : nt.val ≠ 14) :
    objects.create_object st ar s a nt base us dev = ok (newCapA nt.val base us dev, s, a) := by
  have e : ∀ c : U64, nt = c ↔ nt.val = c.val := fun c => ⟨congrArg _, UScalar.eq_of_val_eq⟩
  unfold objects.create_object objects.create_arch_object newCapA
  simp only [e, fl4_abi.consts.object.Tcb, fl4_abi.consts.object.Endpoint, fl4_abi.consts.object.Notification,
    fl4_abi.consts.object.CapTable, fl4_abi.consts.object.Untyped, fl4_abi.consts.object.SchedContext,
    fl4_abi.consts.object.Reply, fl4_abi.consts.object.ArmPageTable, fl4_abi.consts.object.ArmVSpace,
    fl4_abi.consts.object.ArmVcpu, fl4_abi.consts.object.ArmStage2VSpace, fl4_abi.consts.object.ArmHighVSpace,
    fl4_abi.consts.object.ArmSmallPage, fl4_abi.consts.object.ArmLargePage]
  generalize nt.val = n at hn h1 h12 h14 ⊢
  interval_cases n <;> first | omega | rfl | (simp [capability.VM_READ_WRITE])

end

/-! ## Objects from zeroed words -/

/-- A zeroed endpoint is the spec's default (idle) endpoint. -/
theorem ut_epRelA (m : U64 → U64) (T : Set U64) (e : U64) (h0 : m (epHeadA e) = 0#u64) (h8 : m (epTSA e) = 0#u64) :
    EpObjRel m T e Fl4SpecA64.defaultEp := by
  have hq : qOf m e = ⟨0#u64, 0#u64⟩ := by
    unfold qOf; rw [h0, h8]
    congr 1
  have hs : stOf m e = 0#u64 := by unfold stOf; rw [h8]; rfl
  show stOf m e = 0#u64 ∧ QueueRel m T .Ep (qOf m e) []
  exact ⟨hs, hq ▸ QueueRel.nil⟩

/-- A zeroed notification is the spec's default notification. -/
theorem ut_ntfnRelA (m : U64 → U64) (T : Set U64) (n : U64) (h0 : m (epHeadA n) = 0#u64)
    (h8 : m (epTSA n) = 0#u64) (hb : m (nBoundA n) = 0#u64) (hsc : m (nScA n) = 0#u64) :
    NtfnRel1 m T n Fl4SpecA64.defaultNotification := by
  have hq : qOf m n = ⟨0#u64, 0#u64⟩ := by
    unfold qOf; rw [h0, h8]
    congr 1
  have hs : stOf m n = 0#u64 := by unfold stOf; rw [h8]; rfl
  refine ⟨?_, ?_, fun h => absurd hb h, ?_⟩
  · show stOf m n = 0#u64 ∧ QueueRel m T .Ep (qOf m n) []
    exact ⟨hs, hq ▸ QueueRel.nil⟩
  · rw [optRef, ite_eq_left hb]; rfl
  · rw [optRef, ite_eq_left hsc]; rfl

/-- A zeroed reply is the spec's default reply: no TCB, on no SC. -/
theorem ut_replyRelA (m : U64 → U64) (r : U64) (h : m (Endp.rTcbA r) = 0#u64) :
    Fl4SpecA64.defaultReply.replyTcb = optRef (m (Endp.rTcbA r)) ∧ Fl4SpecA64.defaultReply.replySc = none := by
  rw [optRef, ite_eq_left h]; exact ⟨rfl, rfl⟩

/-- A slot of two zero words holds the null cap. -/
theorem ut_capAt_zeroA (m : U64 → U64) (a : U64) (h0 : m a = 0#u64) (h8 : m (wa a 8#u64) = 0#u64) :
    capAtA m a = .Null := by
  unfold capAtA; rw [h0, h8]; rfl

/-- **A zeroed CNode of radix `r`** holds the spec's empty CNode, well formed. -/
theorem ut_cnodeSlotsA (m : U64 → U64) (base : U64) (r : Nat)
    (hz : ∀ idx : List Bool, idx.length = r →
      m (slotAddrA (specPtr base) (Fl4SpecA64.ofBl idx)) = 0#u64 ∧
      m (wa (slotAddrA (specPtr base) (Fl4SpecA64.ofBl idx)) 8#u64) = 0#u64) :
    Fl4SpecA64.wellFormedCnodeN r (Fl4SpecA64.emptyCnode r) ∧
      ∀ idx : List Bool, idx.length = r →
        SlotRelA m (slotAddrA (specPtr base) (Fl4SpecA64.ofBl idx)) (Fl4SpecA64.emptyCnode r idx) := by
  constructor
  · unfold Fl4SpecA64.wellFormedCnodeN
    ext x
    show (Fl4SpecA64.emptyCnode r x ≠ none) ↔ x.length = r
    unfold Fl4SpecA64.emptyCnode
    split <;> simp [*]
  · intro idx h
    refine ⟨.nullCap, by unfold Fl4SpecA64.emptyCnode; rw [ite_eq_left h], ?_⟩
    rw [ut_capAt_zeroA m _ (hz idx h).1 (hz idx h).2]
    exact CapRelA.null

/-! ## Tables -/

/-- **A zeroed Stage-1 table** matches the all-invalid entries of a new `PageTable` or `VSpace`, and of a new
`ArmHighVSpace`'s level-1 table. -/
theorem ut_ptEntriesA (m : U64 → U64) (Tb : Set U64) (Lv : U64 → Nat) (k : Nat) (base : U64)
    (hz : ∀ i : U64, i.val < 512 → m (peAF base i) = 0#u64) :
    (∀ i : U64, i.val < 512 → PteRelA Tb Lv k (m (peAF base i))
        (Fl4SpecA64.ptApply (.normalPT fun _ => .invalidPTE) i.bv)) ∧
    (∀ i : U64, i.val < 512 → PteRelA Tb Lv k (m (peAF base i))
        (Fl4SpecA64.ptApply (.vsRootPT fun _ => .invalidPTE) i.bv)) := by
  constructor <;> intro i hi <;> rw [hz i hi] <;> exact pteRelA_zero_inv Tb Lv k

/-- **A zeroed Stage-2 root** matches the all-invalid entries of a new Stage-2 VSpace. -/
theorem ut_s2EntriesA (m : U64 → U64) (G : U64 → Nat → Prop) (sh : Nat) (base : U64)
    (hz : ∀ i : U64, i.val < 1024 → m (peAF base i) = 0#u64) :
    ∀ i : U64, i.val < 1024 → DescRelE G sh (m (peAF base i)) .invalidPTE ∧ S2AttrE sh (m (peAF base i)) .invalidPTE :=
  fun i hi => by rw [hz i hi]; exact ⟨descRelE_zero G sh, trivial⟩

end

end Fl4ProofsA64.P3
