/-
P3 (aarch64, A64-P3 S3 gen 27, ruling 23:23Z item 2): **finality, against the spec's** — the A64 twin of x86's
`P3/FinBase` (`FinInv`, `FinM`, `KTyped`, `okey`, `Ovl`) and `P3/FinDefs` (`final_iff`, `finF_iff`), as a
standalone carried invariant `FinInvA` (not a [J] premise, not a `JEntA` field).

* **`FinInvA th mem σ G`** (x86 `FinInv`): `kt : KTypedA th σ` (x86 `KTyped`: the spec's CNodes and TCBs are objects
  of the typed heap) and `fm : FinMA mem G.chains` (x86 `FinM`):
  - `conn` (x86 `FinM.conn`; l4v `mdb_chunked`, the reachability half): caps sharing an object are in one chain;
  - `chunk` (l4v `mdb_chunked`, the contiguity half; on x86 it is `MdbInv.chunk`, which A64's `TreeA` does not
    carry, so it is a field here, stated on the object key): between two caps of one non-frame key in a chain every
    cap has that key;
  - `key` (x86 `FinM.key`): caps sharing an object, neither a zombie nor both frames, agree on `okeyA`;
  - `zfin` (x86 `FinM.zfin`; l4v `zombies_final`): a zombie shares no object with another slot's cap.
  **Frame non-nesting** (x86 `FinM.fnest`) holds outright on AArch64: FL4's `same_region_as` of a frame cap with a
  non-frame cap is `false` (objects.rs), so it is the theorem **`fnestA`**, not a field.
* `okeyA` (x86 `okey`): the object a cap names as `same_object_as` compares it. `PageDirectory` / `Pdpt` / `IoPort`
  caps have none (their abstract caps are `NullCap` on AArch64, `absCapA`), x86's `pd` / `pdpt` / `io` keys are
  dropped, `HighVSpace` gets `hv`. **`key_of_soA`** (x86 `key_of_so` / `key_of_so_left`, here unconditional:
  `same_object_as a b` ⟹ `okeyA a = okeyA b`), **`soA_of_keyA`** (x86 `soB_of_key`).
* `grefA` (x86 `gref`): the one generic reference of an abstract cap — **`genObjRefs_absA`** (on AArch64 every
  `absCapA` has at most one, `archGenObjRefs` is empty), **`ovlA_iff`**, **`ovl_of_keyA`** (x86 `ovl_of_key`).
* `NeedsFinA` (x86 `NeedsFin`): the caps whose finalisation depends on finality.
* **`finF_iffA`** (x86 `finF_iff`): for a `NeedsFinA`, non-zombie cap in the MDB, FL4's `is_final_capability` is
  `true` iff no other MDB slot's cap overlaps it (`fin_noOvlA` / `fin_of_noOvlA`; A64 P1's `is_final.true_of` /
  `is_final.false_next` / `is_final.false_prev`).
* **`final_iffA`** (x86 `final_iff`): in related states (`StateRelA`, `MdbLk`'s members, `KTypedA`), the spec's
  `is_final_cap'` is the same condition (`getCap_singleA`, `IsSlotA.absA` (x86 `IsSlot.abs`), `cov_of_ktA` (x86
  `cov_of_kt`), `tcbCnodeMap_someA` (x86 `tcbCnodeMap_some`, seven slots)).
* **`fin_iff_ofA`** (x86 `VsDecFrame.fin_iff_of`): the two together.

`KTypedA` asks every spec CNode (not only the well-formed ones, as x86's) to be a `th` CNode: the radix check comes
from `StateRelA`'s well-formedness instead. No named premise; new module, no existing statement changed.
-/
import Fl4ProofsA64.P3.LookupA
import Fl4ProofsA64.P1.MdbKind
import Fl4ProofsA64.P1.MdbCovZL
import Fl4ProofsA64.P1.MdbStepF
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The object a cap names (x86 `FinBase`) -/

/-- The object a cap names, as `same_object_as` compares it (x86 `OKey`). -/
inductive OKeyA where
  | ep (p : U64) | ntfn (p : U64) | reply (p : U64) | cnode (p r : U64) | thread (p : U64) | irq (i : U64)
  | sc (p sb : U64) | frame (p : U64) (sz : capability.FrameSize) (d : Bool) | pt (p : U64) | pml4 (p : U64)
  | pool (p : U64) | vcpu (p : U64) | ept (p level : U64) | hv (p : U64)

/-- The cap's object key (x86 `okey`). -/
def okeyA : capability.Cap → Option OKeyA
  | .Endpoint p .. => some (.ep p)
  | .Notification p .. => some (.ntfn p)
  | .Reply p _ => some (.reply p)
  | .CNode p r _ _ => some (.cnode p r)
  | .Thread p => some (.thread p)
  | .IrqHandler i => some (.irq i)
  | .SchedContext p sb => some (.sc p sb)
  | .Frame p sz _ d .. => some (.frame p sz d)
  | .PageTable p .. => some (.pt p)
  | .Pml4 p .. => some (.pml4 p)
  | .Vcpu p => some (.vcpu p)
  | .Ept p l .. => some (.ept p l)
  | .HighVSpace p .. => some (.hv p)
  | .AsidPool p _ => some (.pool p)
  | _ => none

/-- A zombie cap (x86 `isZb`). -/
def isZbA : capability.Cap → Bool
  | .Zombie .. => true
  | _ => false

/-- A frame cap (x86 `isFrame`). -/
def isFrameA : capability.Cap → Bool
  | .Frame .. => true
  | _ => false

/-- A key that is not a frame's. -/
def NfKeyA (k : Option OKeyA) : Prop := ∀ p sz d, k ≠ some (.frame p sz d)

/-- Two abstract caps share a generic object reference (x86 `Ovl`). -/
def OvlA (a b : Fl4SpecA64.Cap) : Prop := Fl4SpecA64.genObjRefs a ∩ Fl4SpecA64.genObjRefs b ≠ ∅

theorem OvlA.symm {a b : Fl4SpecA64.Cap} (h : OvlA a b) : OvlA b a := by
  unfold OvlA at *; rwa [Set.inter_comm]

/-- **The spec's CNodes and TCBs are FL4's** (x86 `KTyped`). -/
structure KTypedA (th : TypedHeapA) (σ : Fl4SpecA64.State Unit) : Prop where
  cn : ∀ o r cs, σ.kheap o = some (.cnode r cs) → ∃ p, o = specPtr p ∧ th p = some (.cnode r)
  tc : ∀ o t, σ.kheap o = some (.tcb t) → ∃ p, o = specPtr p ∧ th p = some .tcb

/-- **The MDB part of `FinInvA`** (module docstring; x86 `FinM`). -/
structure FinMA (mem : U64 → U64) (G : List (List U64)) : Prop where
  conn : ∀ ch1 ∈ G, ∀ ch2 ∈ G, ∀ x ∈ ch1, ∀ y ∈ ch2,
    OvlA (absCapA (capAtA mem x)) (absCapA (capAtA mem y)) → ch1 = ch2
  chunk : ∀ ch ∈ G, ∀ (i j k : Nat) (y z y' : U64), ch[i]? = some y → ch[j]? = some z → ch[k]? = some y' →
    i < j → j < k → okeyA (capAtA mem y) = okeyA (capAtA mem y') → okeyA (capAtA mem y) ≠ none →
    NfKeyA (okeyA (capAtA mem y)) → okeyA (capAtA mem z) = okeyA (capAtA mem y)
  key : ∀ x ∈ G.flatten, ∀ y ∈ G.flatten, x ≠ y → OvlA (absCapA (capAtA mem x)) (absCapA (capAtA mem y)) →
    isZbA (capAtA mem x) = false → isZbA (capAtA mem y) = false →
    ¬ (isFrameA (capAtA mem x) = true ∧ isFrameA (capAtA mem y) = true) → okeyA (capAtA mem x) = okeyA (capAtA mem y)
  zfin : ∀ x ∈ G.flatten, ∀ y ∈ G.flatten, x ≠ y → isZbA (capAtA mem x) = true →
    ¬ OvlA (absCapA (capAtA mem x)) (absCapA (capAtA mem y))

/-- **The finality invariant** (module docstring; x86 `FinInv`). -/
structure FinInvA (th : TypedHeapA) (mem : U64 → U64) (σ : Fl4SpecA64.State Unit) (G : MdbGhostA) : Prop where
  kt : KTypedA th σ
  fm : FinMA mem G.chains

/-- The caps whose finalisation is object-specific work (x86 `FinObjKind`, without the caps `absCapA` nulls). -/
def FinObjKindA : capability.Cap → Prop
  | .Endpoint .. | .Notification .. | .Reply .. | .Thread _ | .SchedContext .. | .IrqHandler _
  | .Frame .. | .PageTable .. | .Pml4 .. | .Vcpu .. | .Ept .. | .HighVSpace .. | .AsidPool .. => True
  | _ => False

/-- The caps whose finalisation depends on finality (x86 `NeedsFin`). -/
def NeedsFinA (c : capability.Cap) : Prop :=
  (FinObjKindA c ∧ isFrameA c = false) ∨ (∃ p r gs g, c = .CNode p r gs g) ∨ isZbA c = true

theorem NeedsFinA.nf {c : capability.Cap} (h : NeedsFinA c) : isFrameA c = false := by
  rcases h with ⟨-, h⟩ | ⟨p, r, gs, g, rfl⟩ | h
  · exact h
  · rfl
  · cases c <;> simp_all [isZbA, isFrameA]

theorem needsFin_keyA {c : capability.Cap} (h : NeedsFinA c) (hz : isZbA c = false) : okeyA c ≠ none := by
  rcases h with ⟨h, -⟩ | ⟨p, r, gs, g, rfl⟩ | h
  · cases c <;> simp [FinObjKindA, okeyA] at h ⊢
  · simp [okeyA]
  · rw [hz] at h; cases h

theorem nfKey_ofA {c : capability.Cap} (h : isFrameA c = false) : NfKeyA (okeyA c) := by
  intro p sz d e
  cases c <;> simp [okeyA, isFrameA] at e h

theorem pt_needsFinA (p : U64) (m : Bool) (a v : U64) : NeedsFinA (.PageTable p m a v) :=
  Or.inl ⟨trivial, rfl⟩

/-! ## `same_object_as` against the key -/

set_option maxHeartbeats 1000000 in
theorem frame_keyA {p sz r d m e a v p' sz' r' d' m' e' a' v'}
    (h : objects.same_object_as (.Frame p sz r d m e a v) (.Frame p' sz' r' d' m' e' a' v') = ok true) :
    okeyA (.Frame p sz r d m e a v) = okeyA (.Frame p' sz' r' d' m' e' a' v') := by
  simp only [objects.same_object_as] at h
  by_cases hp : p = p'
  · subst hp
    cases sz <;> cases sz' <;> simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq, read_discriminant,
      capability.FrameSize.read_discriminant, okeyA] at h ⊢ <;> exact h
  · simp [hp] at h

set_option maxHeartbeats 1000000 in
theorem soA_frameA (p : U64) (sz : capability.FrameSize) (r : U64) (d m e : Bool) (a v r' : U64) (m' e' : Bool)
    (a' v' : U64) :
    objects.same_object_as (.Frame p sz r d m e a v) (.Frame p sz r' d m' e' a' v') = ok true := by
  simp only [objects.same_object_as]
  cases sz <;> simp [capability.FrameSize.Insts.CoreCmpPartialEqFrameSize.eq, read_discriminant,
    capability.FrameSize.read_discriminant]

set_option maxHeartbeats 4000000 in
/-- **`same_object_as` ⟹ the same object key** (x86 `key_of_so` / `key_of_so_left`; unconditional on AArch64). -/
theorem key_of_soA {a b : capability.Cap} (h : objects.same_object_as a b = ok true) : okeyA a = okeyA b := by
  cases a <;> cases b <;> first
    | rfl
    | exact frame_keyA h
    | (simp [objects.same_object_as, objects.same_region_as] at h; done)
    | (simp only [objects.same_object_as, objects.same_region_as] at h
       split_ifs at h <;> simp_all [okeyA])

set_option maxHeartbeats 2000000 in
/-- **The same object key ⟹ `same_object_as`** (x86 `soB_of_key`). -/
theorem soA_of_keyA {a b : capability.Cap} (h : okeyA a = okeyA b) (hn : okeyA a ≠ none) :
    objects.same_object_as a b = ok true := by
  cases a <;> simp [okeyA] at hn <;> cases b <;> simp [okeyA] at h
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := h; exact soA_frameA _ _ _ _ _ _ _ _ _ _ _ _ _)
    | (obtain ⟨rfl, rfl⟩ := h; simp [objects.same_object_as, objects.same_region_as])
    | (subst h; simp [objects.same_object_as, objects.same_region_as])

/-- **Frame non-nesting** (x86 `FinM.fnest`, module docstring): a frame cap is `same_region_as` only frame caps. -/
theorem fnestA {c d : capability.Cap} (hc : isFrameA c = true) (h : objects.same_region_as c d = ok true) :
    isFrameA d = true := by
  cases c <;> simp [isFrameA] at hc
  cases d <;> simp [objects.same_region_as, isFrameA] at h ⊢

/-! ## Generic object references (x86 `gref`) -/

/-- The generic object reference of a cap's abstract cap (x86 `gref`). -/
def grefA : capability.Cap → Option Fl4SpecA64.GenObjRef
  | .Endpoint p .. | .Notification p .. | .Reply p _ | .CNode p .. | .Thread p | .Zombie p .. | .SchedContext p _
  | .Frame p .. | .PageTable p .. | .Pml4 p .. | .Vcpu p | .Ept p .. | .HighVSpace p .. | .AsidPool p _ =>
    some (.objRef (specPtr p))
  | .IrqHandler i => some (.iRQRef (BitVec.ofNat 13 i.val))
  | _ => none

/-- The reference a key names. -/
def krefA : OKeyA → Fl4SpecA64.GenObjRef
  | .ep p | .ntfn p | .reply p | .cnode p _ | .thread p | .sc p _ | .frame p _ _ | .pt p | .pml4 p | .pool p
  | .vcpu p | .ept p _ | .hv p => .objRef (specPtr p)
  | .irq i => .iRQRef (BitVec.ofNat 13 i.val)

theorem aobjRef_absFrameEA (e : Bool) (p : Fl4SpecA64.ObjRef) (R : Fl4SpecA64.CapRights)
    (sz : Fl4SpecA64.VMPageSize) (d : Bool) (m : Option (Fl4SpecA64.Asid × Fl4SpecA64.VSpaceRef)) :
    Fl4SpecA64.aobjRef (absFrameE e p R sz d m) = some p := by
  cases e <;> rfl

set_option maxHeartbeats 1000000 in
/-- **An abstract cap's generic references are its `grefA`** (module docstring). -/
theorem genObjRefs_absA (c : capability.Cap) (r : Fl4SpecA64.GenObjRef) :
    r ∈ Fl4SpecA64.genObjRefs (absCapA c) ↔ grefA c = some r := by
  cases c
  case Frame p sz rt d m e a v =>
    cases e <;> simp [Fl4SpecA64.genObjRefs, Fl4SpecA64.objRefs, Fl4SpecA64.capIrqs, Fl4SpecA64.capIrqOpt,
      Fl4SpecA64.archCapSetMap, Fl4SpecA64.archGenObjRefs, Fl4SpecA64.aobjRef, Fl4SpecA64.ArchCap.acapObj,
      Fl4SpecA64.ExtArchCap.objRef, absCapA, grefA, absFrameE] <;> exact eq_comm
  case IrqHandler i =>
    simp [Fl4SpecA64.genObjRefs, Fl4SpecA64.objRefs, Fl4SpecA64.capIrqs, Fl4SpecA64.capIrqOpt,
      Fl4SpecA64.archCapSetMap, Fl4SpecA64.archGenObjRefs, Fl4SpecA64.aobjRef, Fl4SpecA64.ArchCap.acapObj,
      Fl4SpecA64.ExtArchCap.objRef, absCapA, grefA]
    exact ⟨fun ⟨x, hx, e⟩ => by rw [Option.some.inj hx]; exact e, fun e => ⟨_, rfl, e⟩⟩
  all_goals simp [Fl4SpecA64.genObjRefs, Fl4SpecA64.objRefs, Fl4SpecA64.capIrqs, Fl4SpecA64.capIrqOpt,
      Fl4SpecA64.archCapSetMap, Fl4SpecA64.archGenObjRefs, Fl4SpecA64.aobjRef, Fl4SpecA64.ArchCap.acapObj,
      Fl4SpecA64.ExtArchCap.objRef, absCapA, grefA] <;> exact eq_comm

theorem ovlA_iff (a b : capability.Cap) :
    OvlA (absCapA a) (absCapA b) ↔ ∃ r, grefA a = some r ∧ grefA b = some r := by
  unfold OvlA
  rw [← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨r, h1, h2⟩; exact ⟨r, (genObjRefs_absA a r).1 h1, (genObjRefs_absA b r).1 h2⟩
  · rintro ⟨r, h1, h2⟩; exact ⟨r, (genObjRefs_absA a r).2 h1, (genObjRefs_absA b r).2 h2⟩

theorem gref_keyA {c : capability.Cap} {k : OKeyA} (h : okeyA c = some k) : grefA c = some (krefA k) := by
  cases c <;> simp [okeyA] at h <;> subst h <;> rfl

/-- **Caps of one key overlap** (x86 `ovl_of_key`). -/
theorem ovl_of_keyA {a b : capability.Cap} (h : okeyA a = okeyA b) (hn : okeyA a ≠ none) :
    OvlA (absCapA a) (absCapA b) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
  exact (ovlA_iff a b).2 ⟨_, gref_keyA hk, gref_keyA (h ▸ hk)⟩

theorem refs_ne_of_keyA {c : capability.Cap} (hn : okeyA c ≠ none) : Fl4SpecA64.genObjRefs (absCapA c) ≠ ∅ := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
  intro he
  have := (genObjRefs_absA c _).2 (gref_keyA hk)
  rw [he] at this; exact this

/-! ## FL4's finality test (x86 `finF_iff`) -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem idx_ofMemA {l : List U64} {x : U64} (h : x ∈ l) : ∃ i : Nat, l[i]? = some x := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, by rw [List.getElem?_eq_getElem hi, e]⟩

set_option maxHeartbeats 1000000 in
/-- **FL4-final ⟹ no other MDB slot overlaps** (x86 `finF_iff`, `→`). -/
theorem fin_noOvlA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    (h0 : ∀ y ∈ OS, y ≠ 0#u64) (hF : FinMA (L.mem s) G) {x : U64} (hx : x ∈ G.flatten)
    (hN : NeedsFinA (capAtA (L.mem s) x)) (hz : isZbA (capAtA (L.mem s) x) = false)
    (hf : cdt.is_final_capability st s x = ok true) :
    ∀ y ∈ G.flatten, y ≠ x → ¬ OvlA (absCapA (capAtA (L.mem s) x)) (absCapA (capAtA (L.mem s) y)) := by
  intro y hy hyx hov
  have nz : ∀ v ∈ G.flatten, v ≠ 0#u64 := fun v hv => h0 v ((hM.members v).1 hv).1
  by_cases hzy : isZbA (capAtA (L.mem s) y) = true
  · exact hF.zfin y hy x hx hyx hzy hov.symm
  have hk := hF.key x hx y hy (Ne.symm hyx) hov hz (by simpa using hzy)
    (fun h => absurd h.1 (by rw [hN.nf]; decide))
  have hkx : okeyA (capAtA (L.mem s) x) ≠ none := needsFin_keyA hN hz
  have hnf : NfKeyA (okeyA (capAtA (L.mem s) x)) := nfKey_ofA hN.nf
  have notF : cdt.is_final_capability st s x ≠ ok false := fun e => Bool.false_ne_true (okinj (e.symm.trans hf))
  obtain ⟨ch, hch, hxc⟩ := List.mem_flatten.1 hx
  obtain ⟨ch2, hch2, hyc⟩ := List.mem_flatten.1 hy
  obtain rfl := hF.conn ch hch ch2 hch2 x hxc y hyc hov
  obtain ⟨i, hxi⟩ := idx_ofMemA hxc
  obtain ⟨k, hyk⟩ := idx_ofMemA hyc
  have hik : i ≠ k := fun e => hyx (by subst e; rw [hxi] at hyk; exact (Option.some.inj hyk).symm)
  have hilt : i < ch.length := (List.getElem?_eq_some_iff.1 hxi).1
  have hklt : k < ch.length := (List.getElem?_eq_some_iff.1 hyk).1
  rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
  · have hi1 : i + 1 < ch.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, ch[i + 1]? = some b := ⟨_, List.getElem?_eq_getElem hi1⟩
    have hkb : okeyA (capAtA (L.mem s) b) = okeyA (capAtA (L.mem s) x) := by
      by_cases e : i + 1 = k
      · subst e; rw [hb] at hyk; rw [Option.some.inj hyk]; exact hk.symm
      · exact hF.chunk ch hch i (i + 1) k x b y hxi hb hyk (by omega) (by omega) hk hkx hnf
    have hl := hM.chain ch hch i x b hxi hb
    have hbm : b ∈ G.flatten := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hb⟩
    exact notF (is_final.false_next rfl hl.1 (nz b hbm) rfl (soA_of_keyA hkb.symm hkx))
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < ch.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, ch[j]? = some b := ⟨_, List.getElem?_eq_getElem hj⟩
    have hkb : okeyA (capAtA (L.mem s) b) = okeyA (capAtA (L.mem s) x) := by
      by_cases e : j = k
      · subst e; rw [hb] at hyk; rw [Option.some.inj hyk]; exact hk.symm
      · have := hF.chunk ch hch k j (j + 1) y b x hyk hb hxi (by omega) (by omega) hk.symm (hk ▸ hkx) (hk ▸ hnf)
        exact this.trans hk.symm
    have hl := hM.chain ch hch j b x hb hxi
    have hbm : b ∈ G.flatten := List.mem_flatten.2 ⟨ch, hch, List.mem_of_getElem? hb⟩
    exact notF (is_final.false_prev rfl hl.2 (nz b hbm) rfl (soA_of_keyA hkb (hkb ▸ hkx)))

/-- **No other MDB slot overlaps ⟹ FL4-final** (x86 `finF_iff`, `←`). -/
theorem fin_of_noOvlA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    (h0 : ∀ y ∈ OS, y ≠ 0#u64) {x : U64} (hx : x ∈ G.flatten)
    (hkx : okeyA (capAtA (L.mem s) x) ≠ none)
    (hno : ∀ y ∈ G.flatten, y ≠ x → ¬ OvlA (absCapA (capAtA (L.mem s) x)) (absCapA (capAtA (L.mem s) y))) :
    cdt.is_final_capability st s x = ok true := by
  have F := hM.lkF h0
  unfold cdt.is_final_capability
  rw [capA_eq, bind_ok]
  refine is_final.true_of ?_ ?_
  · by_cases hp0 : L.mem s (wa x 16#u64) = 0#u64
    · exact Or.inl hp0
    · right
      obtain ⟨q, hq⟩ := so_total (capA st s (L.mem s (wa x 16#u64))) (capA st s x)
      cases q
      · exact hq
      · exact absurd (ovl_of_keyA (key_of_soA hq).symm hkx) (hno _ (F.pvm x hx hp0) (F.pvne x hx))
  · by_cases hn0 : NxA st s x = 0#u64
    · exact Or.inl hn0
    · right
      obtain ⟨q, hq⟩ := so_total (capA st s x) (capA st s (NxA st s x))
      cases q
      · exact hq
      · exact absurd (ovl_of_keyA (key_of_soA hq) hkx) (hno _ (F.nxm x hx hn0) (F.nxne x hx))

/-- **FL4's test is "no other MDB slot overlaps"** (x86 `finF_iff`), for a `NeedsFinA` cap, not a zombie. -/
theorem finF_iffA {OS : Set U64} {G : List (List U64)} {s : S} (hM : MdbLk st OS G s)
    (h0 : ∀ y ∈ OS, y ≠ 0#u64) (hF : FinMA (L.mem s) G) {x : U64} (hx : x ∈ G.flatten)
    (hN : NeedsFinA (capAtA (L.mem s) x)) (hz : isZbA (capAtA (L.mem s) x) = false) :
    cdt.is_final_capability st s x = ok true ↔
      ∀ y ∈ G.flatten, y ≠ x → ¬ OvlA (absCapA (capAtA (L.mem s) x)) (absCapA (capAtA (L.mem s) y)) :=
  ⟨fin_noOvlA hM h0 hF hx hN hz, fin_of_noOvlA hM h0 hx (needsFin_keyA hN hz)⟩

end

/-! ## The spec's finality (x86 `final_iff`) -/

section spec
open Fl4SpecA64

/-- `get_cap` has at most one outcome, the state unchanged. -/
theorem getCap_singleA {sl : CslotPtr} {σ : State Unit} {c : Cap} (h : (c, σ) ∈ (getCap (Z := Unit) sl σ).1) :
    (getCap (Z := Unit) sl σ).1 = {(c, σ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨h, fun r hr => ?_⟩
  obtain ⟨e2, o, ho, hc⟩ := getCap_memA hr
  obtain ⟨-, o', ho', hc'⟩ := getCap_memA h
  obtain rfl : o' = o := Option.some.inj (ho'.symm.trans ho)
  exact Prod.ext (Option.some.inj (hc.symm.trans hc')) e2

/-- The TCB cap slots (x86 `tcbCnodeMap_some`, seven slots). -/
theorem tcbCnodeMap_someA {t : Tcb} {c : CnodeIndex} {a : Cap} (h : tcbCnodeMap t c = some a) :
    ∃ i, i < tcbSlotsA ∧ c = tcbCnodeIndex i := by
  unfold tcbCnodeMap at h
  dsimp only at h
  by_cases h6 : c = tcbCnodeIndex tcbHighVSpaceSlot
  · exact ⟨6, by decide, h6⟩
  rw [Function.update_of_ne h6] at h
  by_cases h5 : c = tcbCnodeIndex tcbStage2Slot
  · exact ⟨5, by decide, h5⟩
  rw [Function.update_of_ne h5] at h
  by_cases h4 : c = tcbCnodeIndex 4
  · exact ⟨4, by decide, h4⟩
  rw [Function.update_of_ne h4] at h
  by_cases h3 : c = tcbCnodeIndex 3
  · exact ⟨3, by decide, h3⟩
  rw [Function.update_of_ne h3] at h
  by_cases h2 : c = tcbCnodeIndex 2
  · exact ⟨2, by decide, h2⟩
  rw [Function.update_of_ne h2] at h
  by_cases h1 : c = tcbCnodeIndex 1
  · exact ⟨1, by decide, h1⟩
  rw [Function.update_of_ne h1] at h
  by_cases h0 : c = tcbCnodeIndex 0
  · exact ⟨0, by decide, h0⟩
  rw [Function.update_of_ne h0] at h
  cases h

/-- **A slot of `th` as the spec names it** (x86 `IsSlot.abs`). -/
theorem IsSlotA.absA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {y : U64} (h : IsSlotA th y) :
    ∃ sl, AbsSlotA th sl ∧ cslotAddrA sl = y := by
  obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := h
  · have hr60 := cnode_r hP hr
    refine ⟨(specPtr p, bitsOfA i r), ⟨p, rfl, Or.inl (by rw [length_bitsOfA]; exact hr)⟩, ?_⟩
    show slotAddrA (specPtr p) (ofBl (bitsOfA i r)) = _
    rw [ofBl_bitsOfA i r (by omega), Nat.mod_eq_of_lt hi]
  · refine ⟨(specPtr p, tcbCnodeIndex i), ⟨p, rfl, Or.inr ⟨ht, i, hi, rfl⟩⟩, ?_⟩
    show slotAddrA (specPtr p) (ofBl (tcbCnodeIndex i)) = _
    rw [ofBl_tcbIdx i (by unfold tcbSlotsA at hi; omega)]

/-- **Every slot the spec can read is a slot of the typed heap** (x86 `cov_of_kt`). -/
theorem cov_of_ktA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (hK : KTypedA th σ)
    (hR : StateRelA th mem σ) {cref : CslotPtr} {cap' : Cap} (hg : (cap', σ) ∈ (getCap (Z := Unit) cref σ).1) :
    AbsSlotA th cref := by
  obtain ⟨-, o, ho, hc⟩ := getCap_memA hg
  obtain ⟨oref, c⟩ := cref
  simp only at ho hc
  cases o with
  | cnode r cs =>
    obtain ⟨p, rfl, hp⟩ := hK.cn _ r cs ho
    obtain ⟨cs', hk', hwf, -⟩ := hR.cnode p r hp
    rw [ho] at hk'
    obtain rfl : cs = cs' := by cases hk'; rfl
    have hd : c ∈ dom cs := by simp [dom, capOf] at hc ⊢; simp [hc]
    rw [hwf] at hd
    exact ⟨p, rfl, Or.inl (by rw [show c.length = r from hd]; exact hp)⟩
  | tcb t =>
    obtain ⟨p, rfl, hp⟩ := hK.tc _ t ho
    obtain ⟨i, hi, rfl⟩ := tcbCnodeMap_someA (a := cap') hc
    exact ⟨p, rfl, Or.inr ⟨hp, i, hi, rfl⟩⟩
  | _ => simp [capOf] at hc

/-- `CapEqA` preserves `genObjRefs` (mapped `PageTable` virtual-address normalization does not change object refs). -/
theorem CapEqA.genObjRefs_eq {c : capability.Cap} {a : Cap} (h : CapEqA c a) :
    genObjRefs a = genObjRefs (absCapA c) := by
  cases c with
  | PageTable p m asid va =>
    cases m
    · rw [← h]
    · obtain ⟨_, _, rfl, _, _⟩ := CapEqA.pt_mapped_iff.mp h
      rfl
  | _ => rw [← h]

/-- The cap of a slot of `th`, as `get_cap`'s only outcome, related by `CapEqA`. -/
theorem getCap_eqA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (hR : StateRelA th mem σ)
    {sl : CslotPtr} (hs : AbsSlotA th sl) :
    ∃ c, (getCap (Z := Unit) sl σ).1 = {(c, σ)} ∧ CapEqA (capAtA mem (cslotAddrA sl)) c := by
  obtain ⟨c, hc, hrel⟩ := StateRelA.getAbsA hR hs
  exact ⟨c, getCap_singleA hc, hrel.2⟩

/-- The cap of a slot of `th`, as `get_cap`'s only outcome, when it is not a mapped `PageTable`. -/
theorem getCap_absA {th : TypedHeapA} {mem : U64 → U64} {σ : State Unit} (hR : StateRelA th mem σ)
    {sl : CslotPtr} (hs : AbsSlotA th sl)
    (hne : ∀ p asid va, capAtA mem (cslotAddrA sl) ≠ .PageTable p true asid va) :
    (getCap (Z := Unit) sl σ).1 = {(absCapA (capAtA mem (cslotAddrA sl)), σ)} := by
  obtain ⟨c, hc, hrel⟩ := StateRelA.getAbsA hR hs
  rw [← hrel.2.eq_abs hne] at hc
  exact getCap_singleA hc

theorem refs_nullA : genObjRefs (absCapA .Null) = ∅ := by
  ext r; rw [genObjRefs_absA]; simp [grefA]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **Spec finality, in related states** (x86 `final_iff`): no other MDB slot's cap overlaps. -/
theorem final_iffA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s : S} {σ : State Unit}
    {G : List (List U64)} (hR : StateRelA th (L.mem s) σ) (hM : MdbLk st {a | IsSlotA th a} G s)
    (hK : KTypedA th σ) {sl : CslotPtr} (hA : AbsSlotA th sl)
    (hne : genObjRefs (absCapA (capAtA (L.mem s) (cslotAddrA sl))) ≠ ∅) :
    isFinalCap' (absCapA (capAtA (L.mem s) (cslotAddrA sl))) σ ↔
      ∀ y ∈ G.flatten, y ≠ cslotAddrA sl →
        ¬ OvlA (absCapA (capAtA (L.mem s) (cslotAddrA sl))) (absCapA (capAtA (L.mem s) y)) := by
  obtain ⟨cx, hgx, heqx⟩ := getCap_eqA hR hA
  constructor
  · rintro ⟨cref, hset⟩ y hy hyx hov
    obtain ⟨hys, -⟩ := (hM.members y).1 hy
    obtain ⟨ysl, hysl, rfl⟩ := IsSlotA.absA hP hys
    obtain ⟨cy, hgy, heqy⟩ := getCap_eqA hR hysl
    have hx : sl ∈ {cref' : CslotPtr | ∃ cap', ((getCap (Z := Unit) cref' : SMonad Unit Cap) σ).1 = {(cap', σ)} ∧
        genObjRefs (absCapA (capAtA (L.mem s) (cslotAddrA sl))) ∩ genObjRefs cap' ≠ ∅} :=
      ⟨cx, hgx, by rw [heqx.genObjRefs_eq, Set.inter_self]; exact hne⟩
    have hy' : ysl ∈ {cref' : CslotPtr | ∃ cap', ((getCap (Z := Unit) cref' : SMonad Unit Cap) σ).1 = {(cap', σ)} ∧
        genObjRefs (absCapA (capAtA (L.mem s) (cslotAddrA sl))) ∩ genObjRefs cap' ≠ ∅} :=
      ⟨cy, hgy, by rw [heqy.genObjRefs_eq]; exact hov⟩
    rw [hset] at hx hy'
    exact hyx (by rw [(Set.mem_singleton_iff.1 hy').trans (Set.mem_singleton_iff.1 hx).symm])
  · intro hno
    refine ⟨sl, Set.ext fun cref => ⟨fun ⟨cap', hg, hov⟩ => ?_, fun h => ?_⟩⟩
    · have hm : (cap', σ) ∈ (getCap (Z := Unit) cref σ).1 := by rw [hg]; rfl
      have hcr := cov_of_ktA hK hR hm
      obtain ⟨cc, hgc, heqc⟩ := getCap_eqA hR hcr
      rw [hgc] at hg
      obtain rfl : cc = cap' := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 hg)).1
      rw [heqc.genObjRefs_eq] at hov
      by_cases he : cslotAddrA cref = cslotAddrA sl
      · exact Set.mem_singleton_iff.2 (cslotAddrA_inj hP hcr hA he)
      · exfalso
        have hcn : capAtA (L.mem s) (cslotAddrA cref) ≠ .Null := by
          intro e; rw [e, refs_nullA, Set.inter_empty] at hov; exact hov rfl
        exact hno _ ((hM.members _).2 ⟨AbsSlotA.isSlot hP hcr, hcn⟩) he hov
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨cx, hgx, by rw [heqx.genObjRefs_eq, Set.inter_self]; exact hne⟩

/-- **FL4's finality is the spec's** (x86 `VsDecFrame.fin_iff_of`): for a `NeedsFinA`, non-zombie cap of a slot of
`th`, in related states with `FinInvA`. -/
theorem fin_iff_ofA {th : TypedHeapA} {kb : U64} (hP : PlaceA th kb) {s : S} {σ : State Unit}
    {G : MdbGhostA} (hR : StateRelA th (L.mem s) σ) (hM : MdbLk st {a | IsSlotA th a} G.chains s)
    (hFI : FinInvA th (L.mem s) σ G) {sl : CslotPtr} (hA : AbsSlotA th sl)
    (hN : NeedsFinA (capAtA (L.mem s) (cslotAddrA sl))) (hz : isZbA (capAtA (L.mem s) (cslotAddrA sl)) = false) :
    cdt.is_final_capability st s (cslotAddrA sl) = ok true ↔
      isFinalCap' (absCapA (capAtA (L.mem s) (cslotAddrA sl))) σ := by
  have hkx := needsFin_keyA hN hz
  have hx : cslotAddrA sl ∈ G.chains.flatten := (hM.members _).2 ⟨AbsSlotA.isSlot hP hA, fun e =>
    hkx (by rw [show capAtA (L.mem s) (cslotAddrA sl) = .Null from e]; rfl)⟩
  rw [finF_iffA hM (fun y hy => hP.slot_ne0 hy) hFI.fm hx hN hz,
    final_iffA hP hR hM hFI.kt hA (refs_ne_of_keyA hkx)]

end

end spec

end

end Fl4ProofsA64.P3
