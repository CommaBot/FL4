/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C1e Untyped, architecture object types** (port of AArch64 `ConfInvUntypedArch`).

Both runs write the same default object (of any kind) at every new address (`write_same_any`: it keeps `EquivAsidX`; x86 has no VCPU part).
`initArchObjects` is a no-op unless the type is a PML4; then `copyGlobalMappings` copies the kernel-window entries of the global PML4
into each new PML4. With `GlobalsEquivX` (same global PML4 pointer and object) and equal new PML4 objects both runs write the same object.
Premises: the global PML4 and the new PML4s are 4 KiB aligned (`hgal`, `hal`), as in `AcUtInit`; [G] `GlobalsEquivX s t` for the start states.
-/
import Fl4Proofs.P4.ConfUtTopX
import Fl4Proofs.P4.AcUtInit

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Both runs write the same object (of any kind) at `p`. -/
theorem StatesEquivForX.write_same_any {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) (p : ObjRef) (ko : KernelObject) :
    StatesEquivForX P Q R S T (updK s p ko) (updK t p ko) :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updK]
      · simp [updK, Function.update_of_ne e, h.kheap x hx]
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · subst e
        have es : asidPoolOfX (updK s q ko) q = asidPoolOfX (updK t q ko) q := by simp [asidPoolOfX, updK]
        rw [es]
        exact ⟨Iff.rfl, fun _ _ hx hy => by rw [hx] at hy; cases hy; rfl⟩
      · rw [xcb_asidPool_ne e, xcb_asidPool_ne e]; exact ⟨h3, h4⟩ }

theorem xca_reads_write {aag : PASX L} {s t : State DetExt} (h : ReadsEquivX aag s t) (p : ObjRef) (ko : KernelObject) :
    ReadsEquivX aag (updK s p ko) (updK t p ko) :=
  { h with states := fun d hd => StatesEquivForX.write_same_any (h.states d hd) p ko }

theorem xca_affects_write {aag : PASX L} {l : L} {s t : State DetExt} (h : AffectsEquivX aag l s t) (p : ObjRef) (ko : KernelObject) :
    AffectsEquivX aag l (updK s p ko) (updK t p ko) :=
  fun hc => StatesEquivForX.write_same_any (h hc) p ko

theorem rgSt_equiv_any {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (ko : KernelObject) (ptrs : List ObjRef) :
    ReadsEquivX aag (rgSt s ptrs ko) (rgSt t ptrs ko) ∧ AffectsEquivX aag l (rgSt s ptrs ko) (rgSt t ptrs ko) := by
  induction ptrs with
  | nil => exact ⟨hI, hA⟩
  | cons p ps ih => exact ⟨xca_reads_write ih.1 p ko, xca_affects_write ih.2 p ko⟩

/-- `rgSt` keeps equal heap entries equal. -/
theorem rgSt_kheap_eq {s t : State DetExt} (ko : KernelObject) (q : ObjRef) (h : s.kheap q = t.kheap q) (ptrs : List ObjRef) :
    (rgSt s ptrs ko).kheap q = (rgSt t ptrs ko).kheap q := by
  induction ptrs with
  | nil => exact h
  | cons p ps ih =>
    simp only [rgSt, List.foldr_cons] at ih ⊢
    by_cases e : q = p
    · subst e; simp
    · simp [Function.update_of_ne e, ih]

theorem getPml4e_val {σ : State DetExt} {g idx : Word} (hal : g.toNat % 4096 = 0) (hi : idx.toNat < 512) {y : PML4E × State DetExt}
    (h : y ∈ ((getPml4e (g + (idx <<< wordSizeBits)) : SMonad DetExt PML4E) σ).1) :
    ∃ f, σ.kheap g = some (.archObj (.pageMapL4 f)) ∧ y = (f (ucast 9 idx), σ) := by
  unfold Fl4Spec.getPml4e at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨⟨t, s3⟩, hy3, h3⟩ := bind_mem h2
  obtain ⟨hk, hs3⟩ := getPml4_mem hy3
  have e3 := pure_mem h3
  dsimp only at hk hs3 e3
  have hbase := slot_base (b := pml4Bits) rfl hal hi
  have hoff := slot_off (b := pml4Bits) rfl hal hi
  rw [hbase] at hk
  rw [hoff] at e3
  subst hs3
  exact ⟨t, hk, e3⟩

/-- One copied entry, in both runs. -/
theorem copyOne_eq {aag : PASX L} {l : L} {pm g idx : Word} (hal : pm.toNat % 4096 = 0) (hgal : g.toNat % 4096 = 0)
    (hi : idx.toNat < 512) {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hg : s.kheap g = t.kheap g) (hpm : s.kheap pm = t.kheap pm) {x y : Unit × State DetExt}
    (hx : x ∈ ((do
      let offset ← pure (idx <<< wordSizeBits)
      let pme ← getPml4e (g + offset)
      storePml4e (pm + offset) pme : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((do
      let offset ← pure (idx <<< wordSizeBits)
      let pme ← getPml4e (g + offset)
      storePml4e (pm + offset) pme : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.archState = s.archState ∧ y.2.archState = t.archState ∧
      ∀ q, s.kheap q = t.kheap q → x.2.kheap q = y.2.kheap q := by
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨z1, hz1, k1⟩ := bind_mem hy
  have f1 := pure_mem hz1
  subst f1
  obtain ⟨⟨pme, s2⟩, hy2, h2⟩ := bind_mem h1
  obtain ⟨⟨qme, t2⟩, hz2, k2⟩ := bind_mem k1
  obtain ⟨f, hkf, ef⟩ := getPml4e_val hgal hi hy2
  obtain ⟨f', hkf', ef'⟩ := getPml4e_val hgal hi hz2
  have es : s2 = s := (Prod.mk.inj ef).2
  have et : t2 = t := (Prod.mk.inj ef').2
  have hff : f = f' := by
    rw [hg] at hkf
    have h0 : (KernelObject.archObj (.pageMapL4 f)) = .archObj (.pageMapL4 f') := Option.some.inj (hkf.symm.trans hkf')
    cases h0; rfl
  subst hff
  have hpe : pme = qme := by rw [(Prod.mk.inj ef).1, (Prod.mk.inj ef').1]
  subst hpe
  dsimp only at h2 k2
  rw [es] at h2
  rw [et] at k2
  obtain ⟨t0, hk0, e0⟩ := storePml4e_mem h2
  obtain ⟨t1, hk1, e1⟩ := storePml4e_mem k2
  have hbase := slot_base (b := pml4Bits) rfl hal hi
  have hoff := slot_off (b := pml4Bits) rfl hal hi
  rw [hbase] at hk0 hk1 e0 e1
  rw [hoff] at e0 e1
  have htt : t0 = t1 := by
    rw [hpm] at hk0
    have h0 : (KernelObject.archObj (.pageMapL4 t0)) = .archObj (.pageMapL4 t1) := Option.some.inj (hk0.symm.trans hk1)
    cases h0; rfl
  subst htt
  subst e0 e1
  refine ⟨xca_reads_write hI pm _, xca_affects_write hA pm _, rfl, rfl, fun q hq => ?_⟩
  by_cases e : q = pm
  · subst e; simp [updHeap]
  · simp [updHeap, Function.update_of_ne e, hq]

/-- The copy of one entry (the `mapMx` body of `copyGlobalMappings`). -/
def cgmF (g pm : ObjRef) (index : Word) : SMonad DetExt Unit := do
  let offset ← pure (index <<< wordSizeBits)
  let pme ← getPml4e (g + offset)
  storePml4e (pm + offset) pme

theorem mapCopy_eq {aag : PASX L} {l : L} {pm g : Word} (hal : pm.toNat % 4096 = 0) (hgal : g.toNat % 4096 = 0) :
    ∀ (lst : List Word), (∀ a ∈ lst, a.toNat < 512) → ∀ {s t : State DetExt} {x y : Unit × State DetExt},
      ReadsEquivX aag s t → AffectsEquivX aag l s t → s.kheap g = t.kheap g → s.kheap pm = t.kheap pm →
      x ∈ ((NonDet.mapMx (cgmF g pm) lst : SMonad DetExt Unit) s).1 →
      y ∈ ((NonDet.mapMx (cgmF g pm) lst : SMonad DetExt Unit) t).1 →
      ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.archState = s.archState ∧ y.2.archState = t.archState ∧
        ∀ q, s.kheap q = t.kheap q → x.2.kheap q = y.2.kheap q
  | [], _, s, t, x, y, hI, hA, _, _, hx, hy => by
    unfold NonDet.mapMx at hx hy
    rw [pure_mem hx, pure_mem hy]
    exact ⟨hI, hA, rfl, rfl, fun _ h => h⟩
  | a :: lst, hl, s, t, x, y, hI, hA, hg, hpm, hx, hy => by
    unfold NonDet.mapMx at hx hy
    obtain ⟨⟨u, s1⟩, hx1, hx2⟩ := bind_mem hx
    obtain ⟨⟨v, t1⟩, hy1, hy2⟩ := bind_mem hy
    obtain ⟨I1, A1, a1, b1, k1⟩ := copyOne_eq hal hgal (hl a (List.mem_cons_self ..)) hI hA hg hpm hx1 hy1
    dsimp only at I1 A1 a1 b1 k1 hx2 hy2
    obtain ⟨I2, A2, a2, b2, k2⟩ := mapCopy_eq hal hgal lst (fun b hb => hl b (List.mem_cons_of_mem _ hb)) I1 A1
      (k1 g hg) (k1 pm hpm) hx2 hy2
    exact ⟨I2, A2, a2.trans a1, b2.trans b1, fun q hq => k2 q (k1 q hq)⟩

set_option linter.constructorNameAsVariable false in
/-- `copyGlobalMappings` in both runs, from states with the same global PML4. -/
theorem copyGM_eq {aag : PASX L} {l : L} {pm : ObjRef} (hal : pm.toNat % 4096 = 0) {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hgeq : s.archState.x64GlobalPml4 = t.archState.x64GlobalPml4) (hgal : s.archState.x64GlobalPml4.toNat % 4096 = 0)
    (hg : s.kheap s.archState.x64GlobalPml4 = t.kheap s.archState.x64GlobalPml4) (hpm : s.kheap pm = t.kheap pm)
    {x y : Unit × State DetExt} (hx : x ∈ ((copyGlobalMappings pm : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((copyGlobalMappings pm : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 ∧ x.2.archState = s.archState ∧ y.2.archState = t.archState ∧
      ∀ q, s.kheap q = t.kheap q → x.2.kheap q = y.2.kheap q := by
  unfold copyGlobalMappings at hx hy
  obtain ⟨y1, hy1, h1⟩ := bind_mem hx
  have e1 : y1 = (s.archState.x64GlobalPml4, s) := hy1
  subst e1
  obtain ⟨z1, hz1, k1⟩ := bind_mem hy
  have f1 : z1 = (t.archState.x64GlobalPml4, t) := hz1
  subst f1
  dsimp only at h1 k1
  obtain ⟨y2, hy2, h2⟩ := bind_mem h1
  have e2 := pure_mem hy2
  subst e2
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have e3 := pure_mem hy3
  subst e3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have e4 := pure_mem hy4
  subst e4
  obtain ⟨z2, hz2, l2⟩ := bind_mem k1
  have f2 := pure_mem hz2
  subst f2
  obtain ⟨z3, hz3, l3⟩ := bind_mem l2
  have f3 := pure_mem hz3
  subst f3
  obtain ⟨z4, hz4, l4⟩ := bind_mem l3
  have f4 := pure_mem hz4
  subst f4
  dsimp only at h4 l4
  rw [← hgeq] at l4
  have hmem : ∀ a ∈ uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1), a.toNat < 512 := fun a ha => by
    have := mem_uptoEnum9 (by decide) ha
    have h511 : (((1 : Word) <<< ptTranslationBits - 1) : Word).toNat = 511 := by decide
    omega
  generalize (uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1)) = lst at h4 l4 hmem
  exact mapCopy_eq hal hgal lst hmem hI hA hg hpm h4 l4

theorem initArchObjects_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {ty : ApiObjectType} {dev : Bool} {ptr : ObjRef} {n sz : Nat} {refs : List ObjRef}
    (hgeq : ty = .archObject .pml4Obj → s.archState.x64GlobalPml4 = t.archState.x64GlobalPml4)
    (hgal : ty = .archObject .pml4Obj → s.archState.x64GlobalPml4.toNat % 4096 = 0)
    (hal : ty = .archObject .pml4Obj → ∀ r ∈ refs, r.toNat % 4096 = 0)
    (hkg : ty = .archObject .pml4Obj → s.kheap s.archState.x64GlobalPml4 = t.kheap s.archState.x64GlobalPml4)
    (hkr : ty = .archObject .pml4Obj → ∀ r ∈ refs, s.kheap r = t.kheap r)
    {x y : Unit × State DetExt} (hx : x ∈ ((initArchObjects ty dev ptr n sz refs : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((initArchObjects ty dev ptr n sz refs : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold initArchObjects at hx hy
  rcases when_memS hx with ⟨hty, hx'⟩ | ⟨hty, ex⟩
  · rcases when_memS hy with ⟨-, hy'⟩ | ⟨hty', -⟩
    · have hR : ∀ (lst : List ObjRef), (∀ r ∈ lst, r ∈ refs) → ∀ {s t : State DetExt} {x y : Unit × State DetExt},
          ReadsEquivX aag s t → AffectsEquivX aag l s t → s.archState.x64GlobalPml4 = t.archState.x64GlobalPml4 →
          s.archState.x64GlobalPml4.toNat % 4096 = 0 → s.kheap s.archState.x64GlobalPml4 = t.kheap s.archState.x64GlobalPml4 →
          (∀ r ∈ refs, s.kheap r = t.kheap r) →
          x ∈ ((NonDet.mapMx copyGlobalMappings lst : SMonad DetExt Unit) s).1 →
          y ∈ ((NonDet.mapMx copyGlobalMappings lst : SMonad DetExt Unit) t).1 →
          ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
        intro lst
        induction lst with
        | nil =>
          intro _ s t x y hI hA _ _ _ _ hx hy
          unfold NonDet.mapMx at hx hy
          rw [pure_mem hx, pure_mem hy]
          exact ⟨hI, hA⟩
        | cons q lst ih =>
          intro hl s t x y hI hA hge hga hg hk hx hy
          unfold NonDet.mapMx at hx hy
          obtain ⟨⟨u, s1⟩, hx1, hx2⟩ := bind_mem hx
          obtain ⟨⟨v, t1⟩, hy1, hy2⟩ := bind_mem hy
          have hq := hl q (List.mem_cons_self ..)
          obtain ⟨I1, A1, a1, b1, k1⟩ := copyGM_eq (hal hty q hq) hI hA hge hga hg (hk q hq) hx1 hy1
          dsimp only at I1 A1 a1 b1 k1 hx2 hy2
          refine ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) I1 A1 ?_ ?_ ?_ ?_ hx2 hy2
          · rw [a1, b1]; exact hge
          · rw [a1]; exact hga
          · rw [a1]; exact k1 _ hg
          · exact fun r hr => k1 r (hk r hr)
      exact hR refs (fun _ hr => hr) hI hA (hgeq hty) (hgal hty) (hkg hty) (hkr hty) hx' hy'
    · exact absurd hty hty'
  · rcases when_memS hy with ⟨hty', -⟩ | ⟨-, ey⟩
    · exact absurd hty' hty
    · rw [ex, ey]; exact ⟨hI, hA⟩

/-- `setCap` of the same cap into a readable slot keeps equal heap entries equal (and the arch state). -/
theorem setCap_eq {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {c : Cap}
    {slot : CslotPtr} (hp : aag.canRead slot.1) {x y : Unit × State DetExt} (hx : x ∈ ((setCap c slot : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((setCap c slot : SMonad DetExt Unit) t).1) :
    x.2.archState = s.archState ∧ y.2.archState = t.archState ∧ ∀ q, s.kheap q = t.kheap q → x.2.kheap q = y.2.kheap q := by
  obtain ⟨p, cr⟩ := slot
  obtain ⟨ko, ko', hk, hu, rfl⟩ := setCap_mem hx
  obtain ⟨kt, kt', hkt, hut, rfl⟩ := setCap_mem hy
  have e : s.kheap p = t.kheap p := xcl_kheap hI hA (Or.inl hp)
  have hko : ko = kt := Option.some.inj (hk.symm.trans (e.trans hkt))
  subst hko
  have hq : ko' = kt' := CapSlotUpd.unique hu hut
  subst hq
  refine ⟨rfl, rfl, fun q hq => ?_⟩
  by_cases e' : q = p
  · subst e'; simp [updHeap]
  · simp [updHeap, Function.update_of_ne e', hq]

theorem rgSt_kheap_mem {σ : State DetExt} (ko : KernelObject) (q : ObjRef) :
    ∀ ptrs : List ObjRef, q ∈ ptrs → (rgSt σ ptrs ko).kheap q = some ko
  | [], h => absurd h (List.not_mem_nil)
  | p :: ps, h => by
    simp only [rgSt, List.foldr_cons]
    by_cases e : q = p
    · subst e; simp
    · have h' : q ∈ ps := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h e
        · exact h
      have := rgSt_kheap_mem (σ := σ) ko q ps h'
      simp only [rgSt] at this
      simp [Function.update_of_ne e, this]

theorem cgmF_cdt {g pm : ObjRef} {σ : State DetExt} {x : Unit × State DetExt} (index : Word)
    (h : x ∈ ((cgmF g pm index : SMonad DetExt Unit) σ).1) : x.2.cdt = σ.cdt := by
  unfold cgmF at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := pure_mem hy1
  subst e1
  obtain ⟨⟨pme, s2⟩, hy2, h2⟩ := bind_mem h1
  have hs2 : s2 = σ := getPml4e_state hy2
  dsimp only at h2
  rw [hs2] at h2
  obtain ⟨t, -, e⟩ := storePml4e_mem h2
  rw [e]

set_option linter.constructorNameAsVariable false in
theorem initArchObjects_cdt {ty : ApiObjectType} {dev : Bool} {ptr : ObjRef} {n sz : Nat} {refs : List ObjRef} {σ : State DetExt}
    {x : Unit × State DetExt} (h : x ∈ ((initArchObjects ty dev ptr n sz refs : SMonad DetExt Unit) σ).1) : x.2.cdt = σ.cdt := by
  unfold initArchObjects at h
  rcases when_memS h with ⟨-, hm⟩ | ⟨-, e⟩
  · exact mapMx_rel (P := fun _ : ObjRef => True) (R := fun a b : State DetExt => b.cdt = a.cdt) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1)
      (fun pm _ s x hx => by
        unfold copyGlobalMappings at hx
        obtain ⟨y1, hy1, h1⟩ := bind_mem hx
        have e1 : y1 = (s.archState.x64GlobalPml4, s) := hy1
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
        generalize (uptoEnum (getPml4Index pptr_base) ((1 : Word) <<< ptTranslationBits - 1)) = lst at h4
        exact mapMx_rel (P := fun _ : Word => True) (R := fun a b : State DetExt => b.cdt = a.cdt) (fun _ => rfl)
          (fun _ _ _ h1 h2 => h2.trans h1) (fun a _ s x hx => cgmF_cdt a hx) lst (fun _ _ => trivial) _ x h4)
      refs (fun _ _ => trivial) σ x hm
  · rw [e]

/-- **The retype body for any object type** (`retypeBody_rr`, without `hna`). Premises: [G] `GlobalsEquivX s t`; the global PML4
and (for a PML4 retype) the new objects are 4 KiB aligned. -/
theorem retypeBody_rr_any {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (hG : GlobalsEquivX s t) {srcSlot : CslotPtr} {base retypeBase : ObjRef} {newType : ApiObjectType} {objSz : Nat}
    {slots : List CslotPtr} {isDevice : Bool} (hsrc : aag.canRead srcSlot.1)
    (hdest : ∀ d ∈ slots, aag.canRead d.1 ∧ aag.objAbs srcSlot.1 = aag.objAbs d.1) (cs : CdtLab aag s) (ct : CdtLab aag t)
    (hgal : newType = .archObject .pml4Obj → s.archState.x64GlobalPml4.toNat % 4096 = 0)
    (hal : newType = .archObject .pml4Obj → ∀ r ∈ ptrsOf retypeBase slots.length objSz newType, r.toNat % 4096 = 0)
    {x y : Unit × State DetExt}
    (hx : x ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) s).1)
    (hy : y ∈ ((retypeBody srcSlot base retypeBase newType objSz slots isDevice : SMonad DetExt Unit) t).1) :
    ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  unfold retypeBody at hx hy
  obtain ⟨⟨cap, s1⟩, h1, hx1⟩ := bind_mem hx
  obtain ⟨⟨capt, t1⟩, g1, hy1⟩ := bind_mem hy
  obtain ⟨hc, hs1, ht1⟩ := getCap_pair hI hA hsrc h1 g1
  dsimp only at hc hs1 ht1
  subst hc
  obtain rfl : s = s1 := hs1.symm
  obtain rfl : t = t1 := ht1.symm
  obtain ⟨y2, hy2, hx2⟩ := bind_mem hx1
  obtain ⟨z2, hz2, hy2'⟩ := bind_mem hy1
  have e2 := pure_mem hy2
  have f2 := pure_mem hz2
  subst e2 f2
  obtain ⟨y3, hy3, hx3⟩ := bind_mem hx2
  obtain ⟨z3, hz3, hy3'⟩ := bind_mem hy2'
  have e3 := pure_mem hy3
  have f3 := pure_mem hz3
  subst e3 f3
  obtain ⟨⟨u4, s4⟩, hy4, hx4⟩ := bind_mem hx3
  obtain ⟨⟨v4, t4⟩, hz4, hy4'⟩ := bind_mem hy3'
  obtain ⟨hI4, hA4⟩ := xci_setCap hI hA hsrc hy4 hz4
  obtain ⟨a4, b4, k4⟩ := setCap_eq hI hA hsrc hy4 hz4
  dsimp only at a4 b4 k4
  obtain ⟨⟨orefs, s5⟩, hy5, hx5⟩ := bind_mem hx4
  obtain ⟨⟨orefs', t5⟩, hz5, hy5'⟩ := bind_mem hy4'
  obtain ⟨ho, hr⟩ := retypeRegion_mem hy5
  obtain ⟨ho', hr'⟩ := retypeRegion_mem hz5
  dsimp only at ho ho' hr hr'
  have hcd : s4.curDomain = t4.curDomain := hI4.curDomain
  have hk4 : s4.kheap s.archState.x64GlobalPml4 = t4.kheap s.archState.x64GlobalPml4 := k4 _ hG.2.1
  obtain ⟨hI5, hA5, a5, b5, hgk5, hkr5⟩ : ReadsEquivX aag s5 t5 ∧ AffectsEquivX aag l s5 t5 ∧ s5.archState = s.archState ∧
      t5.archState = t.archState ∧ s5.kheap s.archState.x64GlobalPml4 = t5.kheap s.archState.x64GlobalPml4 ∧
      (newType = .archObject .pml4Obj → ∀ r ∈ ptrsOf retypeBase slots.length objSz newType, s5.kheap r = t5.kheap r) := by
    rcases hr with ⟨hu, e⟩ | ⟨hu, e⟩
    · rcases hr' with ⟨-, e'⟩ | ⟨hu', -⟩
      · rw [e, e']
        exact ⟨hI4, hA4, a4, b4, hk4, fun h => absurd (hu.symm.trans h) (by simp)⟩
      · exact absurd hu hu'
    · rcases hr' with ⟨hu', -⟩ | ⟨-, e'⟩
      · exact absurd hu' hu
      · rw [e, e', ← hcd]
        obtain ⟨h1, h2⟩ := rgSt_equiv_any hI4 hA4 (defaultObject newType isDevice objSz s4.curDomain) (ptrsOf retypeBase slots.length objSz newType)
        exact ⟨h1, h2, a4, b4, rgSt_kheap_eq _ _ hk4 _, fun _ r hr =>
          (rgSt_kheap_mem _ r _ hr).trans (rgSt_kheap_mem _ r _ hr).symm⟩
  obtain ⟨⟨u6, s6⟩, hy6, hx6⟩ := bind_mem hx5
  obtain ⟨⟨v6, t6⟩, hz6, hy6'⟩ := bind_mem hy5'
  rw [ho] at hy6 hx6
  rw [ho'] at hz6 hy6'
  have c4 := setCap_cdt' hy4
  have d4 := setCap_cdt' hz4
  have cs5 : CdtLab aag s5 := by
    rcases hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : s4.cdt a = some p := hap; rw [c4] at h'; exact cs a p h')
  have ct5 : CdtLab aag t5 := by
    rcases hr' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro a p hap <;>
      (have h' : t4.cdt a = some p := hap; rw [d4] at h'; exact ct a p h')
  dsimp only at hy6 hz6
  have ec := initArchObjects_cdt hy6
  have ed := initArchObjects_cdt hz6
  dsimp only at ec ed
  obtain ⟨hI6, hA6⟩ := initArchObjects_rr hI5 hA5 (fun h => by rw [a5, b5]; exact hG.1) (fun h => by rw [a5]; exact hgal h)
    (fun h => hal h) (fun h => by rw [a5]; exact hgk5) hkr5 hy6 hz6
  have cs6 : CdtLab aag s6 := fun a p hap => cs5 a p (by have h' : s6.cdt a = some p := hap; rw [ec] at h'; exact h')
  have ct6 : CdtLab aag t6 := fun a p hap => ct5 a p (by have h' : t6.cdt a = some p := hap; rw [ed] at h'; exact h')
  exact createCapLoop_rr _ hI6 hA6 cs6 ct6 (fun z hz => hdest z.1 (List.of_mem_zip hz).1) hx6 hy6'

end

end Fl4Proofs.P4
