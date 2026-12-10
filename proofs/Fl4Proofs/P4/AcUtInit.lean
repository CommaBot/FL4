/-
P4 (DESIGN.md §9), S2f, x86: **`initArchObjects` keeps `Integrity` and `PasRefined`** (x86's `AcUtMach.initArchObjects_MOnly` twin). On x86 a new PML4
gets the kernel window copied in (`copyGlobalMappings`, `Fl4Spec.initArchObjects`), so the step writes the heap: each write is of the new PML4 at an index
at and above `getPml4Index pptr_base`, which gives no VSpace edge (`VsObjShrink`), and the PML4 is the subject's (a fresh object).

Premises: the new PML4s are 4 KiB aligned (from the Untyped cap's alignment and the object size; `hal`) and are default PML4 objects (`hex`).
-/
import Fl4Proofs.P4.AcUtMach
import Fl4Proofs.P4.AcVsWalk

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [HasIoAbs L] [StateExt Z] {aag : PASX L}

theorem pageMapL4_kernel_shrink (f : BitVec 9 → PML4E) (idx : BitVec 9) (e : PML4E) (h : ¬ UserPml4 idx) :
    VsObjShrink (.archObj (.pageMapL4 f)) (.archObj (.pageMapL4 (Function.update f idx e))) where
  vs := ⟨by simp [IsVsObj], by simp [IsVsObj]⟩
  table := fun q hq => by
    obtain ⟨i, t, at', r, hu, hf, hq'⟩ := hq
    by_cases hi : i = idx
    · subst hi; exact absurd hu h
    · exact ⟨i, t, at', r, hu, by simpa [Function.update_of_ne hi] using hf, hq'⟩
  frame := fun q n r h => by simp [VsFrame] at h
  poolEnt := fun r h => by simp [PoolEnt] at h
  pool := fun f' f0 h1 h2 => by simp at h1 h2
  isPool := fun f' h => by simp at h

theorem mem_uptoEnum9 {a b x : Word} (hb : b.toNat < 512) (hx : x ∈ uptoEnum a b) :
    a.toNat ≤ x.toNat ∧ x.toNat ≤ b.toNat := by
  unfold uptoEnum at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range'] at hj
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem getPml4e_state {σ : State Z} {p : ObjRef} {y : PML4E × State Z} (h : y ∈ ((getPml4e p : SMonad Z PML4E) σ).1) :
    y.2 = σ := by
  unfold Fl4Spec.getPml4e at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  have hs3 : s3 = σ := (getPml4_mem hy3).2
  rw [pure_mem h3]
  exact hs3

theorem mapMx_rel {α : Type} {P : α → Prop} {R : State Z → State Z → Prop} (hrefl : ∀ s, R s s)
    (htr : ∀ a b c, R a b → R b c → R a c) {f : α → SMonad Z Unit}
    (hf : ∀ a, P a → ∀ s x, x ∈ (f a s).1 → R s x.2) :
    ∀ (l : List α), (∀ a ∈ l, P a) → ∀ (σ : State Z) (x : Unit × State Z), x ∈ ((NonDet.mapMx f l : SMonad Z Unit) σ).1 →
      R σ x.2
  | [], _, σ, x, h => by unfold NonDet.mapMx at h; rw [pure_mem h]; exact hrefl _
  | a :: l, hl, σ, x, h => by
    unfold NonDet.mapMx at h
    obtain ⟨y, hy, h2⟩ := bind_mem h
    exact htr _ _ _ (hf a (hl a (List.mem_cons_self ..)) σ y hy)
      (mapMx_rel hrefl htr hf l (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _ x h2)

/-- The relation of the copy steps: the PML4 `pm` stays a PML4 and nothing else changes. -/
def CopyRel (aag : PASX L) (pm : ObjRef) (s s' : State Z) : Prop :=
  PasRefined aag s → (∃ f, s.kheap pm = some (.archObj (.pageMapL4 f))) →
    Integrity aag s s' ∧ PasRefined aag s' ∧ ReplyKeep s s' ∧ (∃ f, s'.kheap pm = some (.archObj (.pageMapL4 f))) ∧
      ∀ q, q ≠ pm → s'.kheap q = s.kheap q

theorem CopyRel.refl (pm : ObjRef) (s : State Z) : CopyRel aag pm s s :=
  fun hp hf => ⟨Integrity.refl aag s, hp, ReplyKeep.refl s, hf, fun _ _ => rfl⟩

theorem CopyRel.trans {pm : ObjRef} {a b c : State Z} (h1 : CopyRel aag pm a b) (h2 : CopyRel aag pm b c) :
    CopyRel aag pm a c := fun hp hf => by
  obtain ⟨I1, P1, K1, f1, o1⟩ := h1 hp hf
  obtain ⟨I2, P2, K2, f2, o2⟩ := h2 P1 f1
  exact ⟨Integrity.trans I1 I2, P2, fun r rep h => K1 r rep (K2 r rep h), f2, fun q hq => (o2 q hq).trans (o1 q hq)⟩

/-- One copied entry: a write of the new PML4 at a kernel-window index. -/
theorem copyOne_rel {pm : ObjRef} (hal : pm.toNat % 4096 = 0) (hown : aag.objAbs pm = aag.subject) {g idx : Word}
    (hge : (getPml4Index pptr_base).toNat ≤ idx.toNat) (hle : idx.toNat ≤ 511) {s : State Z} {x : Unit × State Z}
    (hx : x ∈ ((do
      let offset ← pure (idx <<< wordSizeBits)
      let pme ← getPml4e (g + offset)
      storePml4e (pm + offset) pme : SMonad Z Unit) s).1) : CopyRel aag pm s x.2 := by
  intro hs ⟨f0, hpm⟩
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨⟨pme, s2⟩, hy2, h2⟩ := bind_mem h1
  have hs2 : s2 = s := getPml4e_state hy2
  dsimp only at h2
  rw [hs2] at h2
  have hi : idx.toNat < 512 := by omega
  obtain ⟨t, hk, e⟩ := storePml4e_mem h2
  have hbase := slot_base (b := pml4Bits) rfl hal hi
  have hoff := slot_off (b := pml4Bits) rfl hal hi
  rw [hbase] at hk e
  rw [hoff] at e
  have h9 : (ucast 9 idx : BitVec 9).toNat = idx.toNat := by
    rw [show (ucast 9 idx : BitVec 9) = idx.setWidth 9 from rfl, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by simpa using hi)
  have hnu : ¬ UserPml4 (ucast 9 idx) := by
    have e3 : (getPml4Index pptr_base).toNat = 511 := by decide
    unfold UserPml4; rw [h9]; omega
  have hsh := pageMapL4_kernel_shrink t (ucast 9 idx) pme hnu
  rw [e]
  refine ⟨Integrity.of_ownedUpd s pm _ hown, hs.of_vsObjShrink hk rfl rfl rfl rfl hsh, ?_, ⟨Function.update t (ucast 9 idx) pme, by simp [updHeap]⟩, ?_⟩
  · intro r rep h
    by_cases hr : r = pm
    · subst hr; simp [updHeap] at h
    · simpa [updHeap, Function.update_of_ne hr] using h
  · intro q hq
    simp [updHeap, Function.update_of_ne hq]

set_option linter.constructorNameAsVariable false in
theorem copyGM_step {σ : State Z} {pm : ObjRef} (hal : pm.toNat % 4096 = 0) (hown : aag.objAbs pm = aag.subject)
    {x : Unit × State Z} (h : x ∈ ((copyGlobalMappings pm : SMonad Z Unit) σ).1) : CopyRel aag pm σ x.2 := by
  unfold copyGlobalMappings at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 : y1 = (σ.archState.x64GlobalPml4, σ) := hy1
  subst e1
  dsimp only at h1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  dsimp only at h4
  have hmem : ∀ a ∈ uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1),
      (getPml4Index pptr_base).toNat ≤ a.toNat ∧ a.toNat ≤ 511 := fun a ha => by
    have := mem_uptoEnum9 (by decide) ha
    exact ⟨this.1, by have h511 : (((1 : Word) <<< ptTranslationBits - 1) : Word).toNat = 511 := by decide
                      omega⟩
  generalize (uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1)) = lst at h4 hmem
  exact mapMx_rel (P := fun a : Word => (getPml4Index pptr_base).toNat ≤ a.toNat ∧ a.toNat ≤ 511)
    (fun s => CopyRel.refl pm s) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun a ha s x hx => copyOne_rel hal hown ha.1 ha.2 hx) lst hmem _ x h4

/-- **`initArchObjects`** keeps `Integrity` and `PasRefined` and no Reply object appears. -/
theorem initArchObjects_step {σ : State Z} (hp : PasRefined aag σ) {ty : ApiObjectType} {dev : Bool} {ptr : ObjRef}
    {n sz : Nat} {refs : List ObjRef} (hown : ∀ r ∈ refs, aag.objAbs r = aag.subject)
    (hal : ty = .archObject .pml4Obj → ∀ r ∈ refs, r.toNat % 4096 = 0)
    (hex : ty = .archObject .pml4Obj → ∀ r ∈ refs, ∃ f, σ.kheap r = some (.archObj (.pageMapL4 f)))
    {x : Unit × State Z} (h : x ∈ ((initArchObjects ty dev ptr n sz refs : SMonad Z Unit) σ).1) :
    Integrity aag σ x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep σ x.2 := by
  unfold initArchObjects at h
  unfold NonDet.when at h
  by_cases hty : ty = .archObject .pml4Obj
  · rw [if_pos hty] at h
    have hR : ∀ (l : List ObjRef) (s : State Z) (x : Unit × State Z), (∀ r ∈ l, r ∈ refs) →
        x ∈ ((NonDet.mapMx copyGlobalMappings l : SMonad Z Unit) s).1 →
        PasRefined aag s → (∀ r ∈ refs, ∃ f, s.kheap r = some (.archObj (.pageMapL4 f))) →
        Integrity aag s x.2 ∧ PasRefined aag x.2 ∧ ReplyKeep s x.2 ∧
          (∀ r ∈ refs, ∃ f, x.2.kheap r = some (.archObj (.pageMapL4 f))) := by
      intro l
      induction l with
      | nil =>
        intro s x _ hx hs hf
        unfold NonDet.mapMx at hx
        rw [pure_mem hx]
        exact ⟨Integrity.refl aag s, hs, ReplyKeep.refl s, hf⟩
      | cons q l ih =>
        intro s x hl hx hs hf
        unfold NonDet.mapMx at hx
        obtain ⟨y, hy, h2⟩ := bind_mem hx
        obtain ⟨I1, P1, K1, f1, o1⟩ := copyGM_step (aag := aag) (hal hty q (hl q (List.mem_cons_self ..)))
          (hown q (hl q (List.mem_cons_self ..))) hy hs (hf q (hl q (List.mem_cons_self ..)))
        have hf1 : ∀ r ∈ refs, ∃ f, y.2.kheap r = some (.archObj (.pageMapL4 f)) := fun r hr => by
          by_cases hrq : r = q
          · subst hrq; exact f1
          · rw [o1 r hrq]; exact hf r hr
        obtain ⟨I2, P2, K2, f2⟩ := ih y.2 x (fun r hr => hl r (List.mem_cons_of_mem _ hr)) h2 P1 hf1
        exact ⟨Integrity.trans I1 I2, P2, fun r rep hh => K1 r rep (K2 r rep hh), f2⟩
    obtain ⟨I, P, K, -⟩ := hR refs σ x (fun _ hr => hr) h hp (hex hty)
    exact ⟨I, P, K⟩
  · rw [if_neg hty] at h
    rw [pure_mem h]
    exact ⟨Integrity.refl aag σ, hp, ReplyKeep.refl σ⟩

end

end Fl4Proofs.P4
