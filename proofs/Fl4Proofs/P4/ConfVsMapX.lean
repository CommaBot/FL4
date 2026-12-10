/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, the map invocations** (l4v `perform_page_*_invocation_reads_respects`, map arms).

`pageMap`, `pageTableMap`, `pageDirectoryMap`, `pdptMap`: `setCap cap ctSlot` (`xci_setCap`), one `store{Pte,Pde,Pdpte,Pml4e}`, the ASID read off the cap
(the same in both runs), `invalidatePageStructureCacheAsid` (a hardware op: `xcb_rr_machineOpLift`, [P] `X86HwP`). A store writes a table object
that is not an ASID pool: both runs write the table with one entry set to the same value; where the table is observed the old tables agree
(`xcv_states`). No write permission is needed for confidentiality. Hypothesis: the cap slot is readable. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfAsidPoolX
import Fl4Proofs.P4.AcVsWalk

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A kernel object that is not an ASID pool. -/
def NotPool (ko : KernelObject) : Prop := ∀ a, ko ≠ .archObj (.asidPool a)

theorem xcv_none {σ : State DetExt} {p : ObjRef} {ko : KernelObject} (h : NotPool ko) : asidPoolOfX (updHeap σ p ko) p = none := by
  simp only [asidPoolOfX, updHeap, Function.update_self]
  split
  · next pool hh => exact (h pool (Option.some.inj hh)).elim
  · rfl

theorem xcv_states {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {p : ObjRef} {ko ko' : KernelObject}
    (hn : NotPool ko) (hn' : NotPool ko') (hp : P p → ko = ko') :
    StatesEquivForX P Q R S T (updHeap s p ko) (updHeap t p ko') :=
  { h with
    kheap := fun x hx => by
      by_cases e : x = p
      · subst e; simp [updHeap, hp hx]
      · simp [updHeap, Function.update_of_ne e, h.kheap x hx]
    asids := fun a ha hr => by
      obtain ⟨h1, h2⟩ := h.asids a ha hr
      refine ⟨h1, fun q hq => ?_⟩
      obtain ⟨h3, h4⟩ := h2 q hq
      by_cases e : q = p
      · subst e
        rw [xcv_none hn, xcv_none hn']
        exact ⟨Iff.rfl, fun x y hx _ => by simp at hx⟩
      · have n1 : asidPoolOfX (updHeap s p ko) q = asidPoolOfX s q := by simp [asidPoolOfX, updHeap, Function.update_of_ne e]
        have n2 : asidPoolOfX (updHeap t p ko') q = asidPoolOfX t q := by simp [asidPoolOfX, updHeap, Function.update_of_ne e]
        rw [n1, n2]; exact ⟨h3, h4⟩ }

/-- Both runs write a non-pool object over the table at `p`; equal old tables give equal new ones. -/
theorem xcv_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) {p : ObjRef}
    {k k' n n' : KernelObject} (hk : s.kheap p = some k) (hk' : t.kheap p = some k') (hn : NotPool n) (hn' : NotPool n')
    (he : k = k' → n = n') :
    ReadsEquivX aag (updHeap s p n) (updHeap t p n') ∧ AffectsEquivX aag l (updHeap s p n) (updHeap t p n') := by
  have key : ∀ {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop},
      StatesEquivForX P Q R S T s t → StatesEquivForX P Q R S T (updHeap s p n) (updHeap t p n') := fun h =>
    xcv_states h hn hn' fun hx => by
      have e : s.kheap p = t.kheap p := h.kheap p hx
      rw [hk, hk'] at e
      exact he (Option.some.inj e)
  exact ⟨{ hI with states := fun d hd => key (hI.states d hd) }, fun hc => key (hA hc)⟩

theorem storePte_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) (e : PTE) : ERun aag l (storePte p e : SMonad DetExt Unit) s t := by
  intro x hx y hy
  obtain ⟨t1, hk, rfl⟩ := storePte_mem hx
  obtain ⟨t2, hk', rfl⟩ := storePte_mem hy
  exact ⟨rfl, xcv_rr hI hA hk hk' (fun _ h => by cases h) (fun _ h => by cases h) fun e => by simp at e; subst e; rfl⟩

theorem storePde_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) (e : PDE) : ERun aag l (storePde p e : SMonad DetExt Unit) s t := by
  intro x hx y hy
  obtain ⟨t1, hk, rfl⟩ := storePde_mem hx
  obtain ⟨t2, hk', rfl⟩ := storePde_mem hy
  exact ⟨rfl, xcv_rr hI hA hk hk' (fun _ h => by cases h) (fun _ h => by cases h) fun e => by simp at e; subst e; rfl⟩

theorem storePdpte_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) (e : PDPTE) : ERun aag l (storePdpte p e : SMonad DetExt Unit) s t := by
  intro x hx y hy
  obtain ⟨t1, hk, rfl⟩ := storePdpte_mem hx
  obtain ⟨t2, hk', rfl⟩ := storePdpte_mem hy
  exact ⟨rfl, xcv_rr hI hA hk hk' (fun _ h => by cases h) (fun _ h => by cases h) fun e => by simp at e; subst e; rfl⟩

theorem storePml4e_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (p : ObjRef) (e : PML4E) : ERun aag l (storePml4e p e : SMonad DetExt Unit) s t := by
  intro x hx y hy
  obtain ⟨t1, hk, rfl⟩ := storePml4e_mem hx
  obtain ⟨t2, hk', rfl⟩ := storePml4e_mem hy
  exact ⟨rfl, xcv_rr hI hA hk hk' (fun _ h => by cases h) (fun _ h => by cases h) fun e => by simp at e; subst e; rfl⟩

theorem inval_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (v : ObjRef) (a : Asid) : ERun aag l (invalidatePageStructureCacheAsid v a : SMonad DetExt Unit) s t :=
  fun x hx y hy => xcb_rr_machineOpLift (X86HwP.laws.pageStructCache _ _) s t hI hA trivial trivial x hx y hy

theorem pureRR {α : Type} {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (a : α) : ERun aag l (pure a : SMonad DetExt α) s t := by
  intro x hx y hy
  rw [pure_mem hx, pure_mem hy]
  exact ⟨rfl, hI, hA⟩

theorem pageTableMap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cap : Cap) {ct : CslotPtr} (pde : PDE) (pdSlot vspace : ObjRef) (hs : aag.canRead ct.1) :
    ERun aag l (performPageTableInvocation (.pageTableMap cap ct pde pdSlot vspace) : SMonad DetExt Unit) s t := by
  unfold performPageTableInvocation
  refine rr_bind (setCapRR hI hA _ hs) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
  refine rr_bind (storePde_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
  intro x hx y hy
  split at hx
  · first | dsimp only at hy | skip
    exact (pureBind_rr (f := fun a => invalidatePageStructureCacheAsid (addrFromPPtr vspace) a) (inval_rr hI2 hA2 _ _)) x hx y hy
  · simp [NonDet.fail] at hx

theorem pageDirectoryMap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cap : Cap) {ct : CslotPtr} (e : PDPTE) (slot vspace : ObjRef) (hs : aag.canRead ct.1) :
    ERun aag l (performPageDirectoryInvocation (.pageDirectoryMap cap ct e slot vspace) : SMonad DetExt Unit) s t := by
  unfold performPageDirectoryInvocation
  refine rr_bind (setCapRR hI hA _ hs) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
  refine rr_bind (storePdpte_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
  intro x hx y hy
  split at hx
  · first | dsimp only at hy | skip
    exact (pureBind_rr (f := fun a => invalidatePageStructureCacheAsid (addrFromPPtr vspace) a) (inval_rr hI2 hA2 _ _)) x hx y hy
  · simp [NonDet.fail] at hx

theorem pdptMap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cap : Cap) {ct : CslotPtr} (e : PML4E) (slot vspace : ObjRef) (hs : aag.canRead ct.1) :
    ERun aag l (performPdptInvocation (.pdptMap cap ct e slot vspace) : SMonad DetExt Unit) s t := by
  unfold performPdptInvocation
  refine rr_bind (setCapRR hI hA _ hs) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
  refine rr_bind (storePml4e_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
  intro x hx y hy
  split at hx
  · first | dsimp only at hy | skip
    exact (pureBind_rr (f := fun a => invalidatePageStructureCacheAsid (addrFromPPtr vspace) a) (inval_rr hI2 hA2 _ _)) x hx y hy
  · simp [NonDet.fail] at hx

theorem pageMap_rr [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (cap : Cap) {ct : CslotPtr} (entries : VMPageEntry × ObjRef) (vspace : ObjRef) (hs : aag.canRead ct.1) :
    ERun aag l (performPageInvocation (.pageMap cap ct entries vspace) : SMonad DetExt (List Data)) s t := by
  obtain ⟨en, slot⟩ := entries
  unfold performPageInvocation
  refine rr_bind (setCapRR hI hA _ hs) (fun _ s1 t1 _ _ hI1 hA1 => ?_)
  rcases en with pte | pde | pdpte
  · refine rr_bind (storePte_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    intro x hx y hy
    split at hx
    · first | dsimp only at hy | skip
      exact (pureBind_rr (f := fun a => (invalidatePageStructureCacheAsid (addrFromPPtr vspace) a >>= fun _ => return [] : SMonad DetExt (List Data)))
        (rr_bind (inval_rr hI2 hA2 _ _) (fun _ _ _ _ _ hI3 hA3 => pureRR hI3 hA3 _))) x hx y hy
    · simp [NonDet.fail] at hx
  · refine rr_bind (storePde_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    intro x hx y hy
    split at hx
    · first | dsimp only at hy | skip
      exact (pureBind_rr (f := fun a => (invalidatePageStructureCacheAsid (addrFromPPtr vspace) a >>= fun _ => return [] : SMonad DetExt (List Data)))
        (rr_bind (inval_rr hI2 hA2 _ _) (fun _ _ _ _ _ hI3 hA3 => pureRR hI3 hA3 _))) x hx y hy
    · simp [NonDet.fail] at hx
  · refine rr_bind (storePdpte_rr hI1 hA1 _ _) (fun _ s2 t2 _ _ hI2 hA2 => ?_)
    intro x hx y hy
    split at hx
    · first | dsimp only at hy | skip
      exact (pureBind_rr (f := fun a => (invalidatePageStructureCacheAsid (addrFromPPtr vspace) a >>= fun _ => return [] : SMonad DetExt (List Data)))
        (rr_bind (inval_rr hI2 hA2 _ _) (fun _ _ _ _ _ hI3 hA3 => pureRR hI3 hA3 _))) x hx y hy
    · simp [NonDet.fail] at hx

end

end Fl4Proofs.P4
