/-
P1 (aarch64): PageTable Map preserves the domains of every live root.
Named premises: none.
-/
import Fl4ProofsA64.P1.S1aR2MapTypes

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st]
  {H : Heap} {OS Pt Pp Tb Hr Te Kt : Set U64} {Lv Re bits : U64 → Nat} {n : U64}
  {s q : S} {slot addr word tag asid ptr saved : U64} {level va : Nat}

private theorem nativeKey (p : U64) (m : Bool) (a : U64) :
    RngKeyA (.Pml4 p m a) ∧ ptrA (.Pml4 p m a) = p := by
  have phys := physA_eq (.Pml4 p m a)
  have pointer := ptrA_eq (.Pml4 p m a)
  simp only [objects.cap_is_physical] at phys
  simp only [capability.Cap.ptr] at pointer
  exact ⟨⟨(okinj phys).symm, rfl, rfl⟩, (okinj pointer).symm⟩

/-- When a named object contains the selected slot, its object-relative offset
comes from the corresponding cap kind and the executable user window. -/
private theorem selectedWithinNamed (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    {x p offset : U64} {z : Nat} (hx : x ∈ OS) (object : H p = some (.other z))
    (key : RngKeyA (capA st s x)) (pointer : ptrA (capA st s x) = p)
    (bound : offset.val < 2 ^ z) (address : wa p offset = addr) :
    ∃ off : U64, ∃ base : Nat, ∃ y ∈ OS,
      MapV (capA st s y) p ∧ ptrA (capA st s y) = p ∧ kindA (capA st s y) = kindA (capA st s x) ∧
      off.val < s1aTableWidth tag n level ∧
      offset.val = (if kindA (capA st s x) = 25 then 4096 else 0) + off.val ∧
      s1aUserRange tag n (base + off.val / 8 * 2 ^ level) (2 ^ level) ∧
      (kindA (capA st s x) = 17 → tag = 0#u64 ∧ level = 39) ∧
      (kindA (capA st s x) = 19 → tag = 1#u64 ∧ level = s1aTopShift 1#u64 n) ∧
      (kindA (capA st s x) = 25 → tag = 2#u64 ∧ level = 30 ∧ base = 2 ^ 64 - 2 ^ 39) := by
  obtain ⟨t, base, off, walk, limit, al, position, _, _, _, range⟩ := path.entry
  obtain ⟨y, hy, owner, delta, z', obj, _, inside, word, mapped, key', pointer', _, _, offsetEq, _, _,
    native, stage2, high⟩ := h.pathStorageOwner walk (lt_of_lt_of_le limit (s1aTableWidth.leStorage tag n level))
  have words := address.trans (position.trans word)
  have sameObject : owner = p := by
    by_contra ne
    exact tableWordsNe heap obj object ne inside bound words.symm
  cases sameObject
  have kind := kinds.kind y hy x hx key' key (pointer'.trans pointer.symm)
  have sameOffset : offset.val = delta.val := by
    have fits := heap.fits p _ object
    have fits' := heap.fits p _ obj
    simp only [HKind.bits] at fits fits'
    have e := congrArg UScalar.val words
    rw [wadd_val (by omega : p.val + offset.val < 2 ^ 64),
        wadd_val (by omega : p.val + delta.val < 2 ^ 64)] at e
    omega
  rw [kind] at offsetEq native stage2 high
  exact ⟨off, base, y, hy, mapped, pointer', kind, limit, sameOffset.trans offsetEq, range, native, stage2, high⟩

private theorem rootCapKept (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved))
    {x : U64} (hx : x ∈ OS) {cap : capability.Cap}
    (different : cap ≠ .PageTable ptr true asid saved) (eq : capA st q x = cap) :
    capA st s x = cap := by
  by_cases same : x = slot
  · rw [same, write.cap] at eq
    exact (different eq.symm).elim
  · exact (write.other x hx same).symm.trans eq

set_option maxHeartbeats 3400000 in
/-- An exact user-slot write preserves the root domains when the root caps survive. -/
theorem S1aMapWrite.rootSlotsOfCaps {written : capability.Cap} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word written)
    (keep : ∀ x ∈ OS, ∀ c, (kindA c = 17 ∨ kindA c = 19 ∨ kindA c = 25) → capA st q x = c → capA st s x = c) :
    S1aRootSlots st OS Kt n q := by
  constructor
  · intro x hx p m a cap o ⟨lower, bound⟩ al
    have old := keep x hx _ (by simp [kindA]) cap
    have obj := h.nativeRoots x hx p m a old
    have outside : wa p o ≠ addr := by
      intro eq
      have keys := nativeKey p m a
      obtain ⟨off, _, _, _, _, _, _, width, offset, _, origin, _⟩ :=
        selectedWithinNamed h heap kinds path hx obj.1 (old ▸ keys.1) (old ▸ keys.2) bound eq
      have kind : kindA (capA st s x) = 17 := by rw [old]; rfl
      obtain ⟨stage, shift⟩ := origin kind
      rw [stage, shift] at width
      change off.val < 2048 at width
      rw [kind] at offset
      simp only [show (17 : Nat) ≠ 25 by decide, if_false, Nat.zero_add] at offset
      omega
    rw [write.memory _ (Or.inl ⟨p, obj.2, o, bound, al, rfl⟩) outside]
    exact h.rootSlots.native x hx p m a old o ⟨lower, bound⟩ al
  · intro x hx p m a v cap o ⟨lower, bound⟩ al
    have old := keep x hx _ (by simp [kindA]) cap
    have obj := h.eptRoots x hx p 0#u64 m a v old
    have outside : wa p o ≠ addr := by
      intro eq
      obtain ⟨off, _, _, _, _, _, _, width, offset, _, _, origin, _⟩ :=
        selectedWithinNamed h heap kinds path hx obj.1 (old ▸ RngKeyA.ept p 0#u64 m a v)
          (old ▸ ptrA_ept p 0#u64 m a v) bound eq
      have kind : kindA (capA st s x) = 19 := by rw [old]; rfl
      obtain ⟨stage, shift⟩ := origin kind
      rw [stage, shift] at width
      rw [kind] at offset
      simp only [show (19 : Nat) ≠ 25 by decide, if_false, Nat.zero_add] at offset
      omega
    have word : PtWb {p} (fun _ => 13) (wa p o) := ⟨p, Set.mem_singleton p, o, bound, al, rfl⟩
    have loc := ptw_mono obj.2 (ptwb_gran (fun _ _ => Or.inr rfl) word)
    rw [write.memory _ (Or.inl loc) outside]
    exact h.rootSlots.stage2 x hx p m a v old o ⟨lower, bound⟩ al
  · intro x hx p m a cap o bound al valid
    have old := keep x hx _ (by simp [kindA]) cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, old⟩
    have keep := write.highHeader h heap kinds path live o (by omega) al
    rw [keep] at valid ⊢
    exact h.rootSlots.highCopies x hx p m a old o bound al valid
  · intro x hx p m a cap o unused al
    have old := keep x hx _ (by simp [kindA]) cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, m, a, old⟩
    have obj := h.highObjects x hx p m a old
    have outside : wa (wa p 4096#u64) o ≠ addr := by
      intro eq
      have granule : (4096#u64 : U64).val = 4096 := rfl
      have span : (4096#u64 : U64).val + o.val < 2 ^ 64 := by rw [granule]; have := unused.1; omega
      let delta := wa 4096#u64 o
      have deltaVal : delta.val = 4096 + o.val := (wadd_val span).trans (congrArg (· + o.val) granule)
      have inObject : delta.val < 2 ^ 13 := by rw [deltaVal]; have := unused.1; omega
      have atWord : wa p delta = addr := (waddA_assoc p 4096#u64 o span).symm.trans eq
      obtain ⟨off, base, _, _, _, _, _, _, offset, range, _, _, origin⟩ :=
        selectedWithinNamed h heap kinds path hx obj (old ▸ RngKeyA.hv p m a)
          (old ▸ ptrA_hv p m a) inObject atWord
      have kind : kindA (capA st s x) = 25 := by rw [old]; rfl
      obtain ⟨stage, shift, initial⟩ := origin kind
      rw [kind] at offset
      simp only [ite_eq_left rfl, ite_true, deltaVal] at offset
      have same : o.val = off.val := by omega
      rw [stage, shift, initial, ← same] at range
      simp only [s1aUserRange, show (2#u64 : U64) ≠ 0#u64 by decide, if_false, ite_eq_left rfl, ite_true,
        P0.Consts.fl4_abi.consts.HIGH_VSPACE_BASE.val_eq, P0.Consts.fl4_abi.consts.HIGH_VSPACE_TOP.val_eq] at range
      norm_num at range
      rcases unused.2 with under | over <;> omega
    have placed := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
    rw [write.memory _ (Or.inl ⟨_, placed, o, unused.1, al, rfl⟩) outside]
    exact h.rootSlots.highPrivate x hx p m a old o unused al

/-- PageTable Map preserves the approved zero and copied-subtree root slots. -/
theorem S1aMapWrite.rootSlots (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved)) :
    S1aRootSlots st OS Kt n q :=
  write.rootSlotsOfCaps h heap kinds path fun x hx c kind eq =>
    rootCapKept write hx (by
      intro same
      rw [same] at kind
      simp [kindA] at kind) eq

private theorem mapVNative {p : U64} {c : capability.Cap}
    (kind : kindA c = 17) (mapped : MapV c p) : ∃ a, c = .Pml4 p true a := by
  cases c <;> simp_all [kindA, MapV]

private theorem mapVHigh {p : U64} {c : capability.Cap}
    (kind : kindA c = 25) (pointer : ptrA c = p) (mapped : MapV c p) :
    ∃ a, c = .HighVSpace p true a := by
  cases c <;> simp_all [kindA, MapV, ptrA_hv]
  exact mapped.elim id And.left

/-- User-slot writes cannot populate either kind of unassigned Stage-1 root. -/
theorem S1aMapWrite.emptyRootsOfCaps {written : capability.Cap} (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word written)
    (keep : ∀ x ∈ OS, ∀ c, (kindA c = 17 ∨ kindA c = 19 ∨ kindA c = 25) → capA st q x = c → capA st s x = c) :
    (∀ x ∈ OS, ∀ p a, capA st q x = .Pml4 p false a →
      ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = 0#u64) ∧
    (∀ x ∈ OS, ∀ p a, capA st q x = .HighVSpace p false a →
      ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa (wa p 4096#u64) o) = 0#u64) := by
  constructor
  · intro x hx p a cap o bound al
    have old := keep x hx _ (by simp [kindA]) cap
    have obj := h.nativeRoots x hx p false a old
    have off : wa p o ≠ addr := by
      intro eq
      have keys := nativeKey p false a
      obtain ⟨_, _, y, hy, mapped, _, kind, _⟩ :=
        selectedWithinNamed h heap kinds path hx obj.1 (old ▸ keys.1) (old ▸ keys.2) bound eq
      rw [old] at kind
      obtain ⟨other, assigned⟩ := mapVNative kind mapped
      have refs := h.capRefs.references x hx y hy (1, p) (by rw [old]; rfl) (by rw [assigned]; rfl)
      rw [old, assigned] at refs
      cases refs
    rw [write.memory _ (Or.inl ⟨p, obj.2, o, bound, al, rfl⟩) off]
    exact h.capRefs.nativeEmpty x hx p a old o bound al
  · intro x hx p a cap o bound al
    have old := keep x hx _ (by simp [kindA]) cap
    have live : p ∈ Hr := by rw [h.highRoots]; exact ⟨x, hx, false, a, old⟩
    have off : wa (wa p 4096#u64) o ≠ addr := by
      intro eq
      have granule : (4096#u64 : U64).val = 4096 := rfl
      have span : (4096#u64 : U64).val + o.val < 2 ^ 64 := by rw [granule]; omega
      let delta := wa 4096#u64 o
      have deltaVal : delta.val = 4096 + o.val := (wadd_val span).trans (congrArg (· + o.val) granule)
      have inside : delta.val < 2 ^ 13 := by rw [deltaVal]; omega
      have location : wa p delta = addr := (waddA_assoc p 4096#u64 o span).symm.trans eq
      obtain ⟨_, _, y, hy, mapped, ptr, kind, _⟩ :=
        selectedWithinNamed h heap kinds path hx (h.highObjects x hx p false a old)
          (old ▸ RngKeyA.hv p false a) (old ▸ ptrA_hv p false a) inside location
      rw [old] at kind
      obtain ⟨other, assigned⟩ := mapVHigh kind ptr mapped
      have refs := h.capRefs.references x hx y hy (3, p) (by rw [old]; rfl) (by rw [assigned]; rfl)
      rw [old, assigned] at refs
      cases refs
    have placed := h.highFootprint ⟨p, live, Or.inr ⟨rfl, rfl⟩⟩
    rw [write.memory _ (Or.inl ⟨_, placed, o, bound, al, rfl⟩) off]
    exact h.capRefs.highEmpty x hx p a old o bound al

/-- An exact user-slot write preserves the empty unassigned Stage-1 roots. -/
theorem S1aMapWrite.emptyRoots (h : S1aR2 st H OS Pt Pp Tb Hr Te Kt Lv Re bits n s)
    (heap : HeapOK H) (kinds : KindA st OS s)
    (path : S1aSlotAt st Pp n s tag asid va level addr)
    (write : S1aMapWrite st OS Pt s q slot addr word (.PageTable ptr true asid saved)) :
    (∀ x ∈ OS, ∀ p a, capA st q x = .Pml4 p false a →
      ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa p o) = 0#u64) ∧
    (∀ x ∈ OS, ∀ p a, capA st q x = .HighVSpace p false a →
      ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem q (wa (wa p 4096#u64) o) = 0#u64) :=
  write.emptyRootsOfCaps h heap kinds path fun x hx c kind eq =>
    rootCapKept write hx (by
      intro same
      rw [same] at kind
      simp [kindA] at kind) eq

end Fl4ProofsA64.P1.W7.R.ST
