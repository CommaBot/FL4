/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C2a, `performAsidPoolInvocation`** (l4v `invoke_asid_pool_reads_respects`).

`.assign asid pool ctSlot`: read the PML4 cap (`getCap_pair`), write it back with the ASID (`xci_setCap`), then `storeAsidPoolEntry`:
read the pool, update one entry, write the pool. The pool write is an architecture-object write (`ConfBaseX` has non-architecture writes
only): both runs write the pool with the same entry updated; where the pool is observed the old pools agree, and the ASID equivalence
`EquivAsidX` is kept because the entry written is the same and the other entries are compared by the old equivalence.
Hypothesis: the PML4 cap slot is readable. No new [J]/[P]/[W].
-/
import Fl4Proofs.P4.ConfIrqX
import Fl4Proofs.P4.AcVsDel

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- Both runs write the pool at `p` with entry `i` set to `v`. -/
theorem xca_states {P : ObjRef → Prop} {Q : Irq → Prop} {R : Asid → Prop} {S : Domain → Prop} {T : IoPort → Prop}
    {s t : State DetExt} (h : StatesEquivForX P Q R S T s t) {p : ObjRef} {q q' : AsidLowIndex → Option ObjRef}
    (hq : s.kheap p = some (.archObj (.asidPool q))) (hq' : t.kheap p = some (.archObj (.asidPool q')))
    (i : AsidLowIndex) (v : Option ObjRef) :
    StatesEquivForX P Q R S T (updHeap s p (.archObj (.asidPool (Function.update q i v))))
      (updHeap t p (.archObj (.asidPool (Function.update q' i v)))) := by
  have hp : P p → q = q' := fun hx => by
    have e : s.kheap p = t.kheap p := h.kheap p hx
    rw [hq, hq'] at e
    simpa using e
  refine { h with
    kheap := fun x hx => ?_
    asids := fun x hne hr => ?_ }
  · by_cases e : x = p
    · subst e
      simp [updHeap, hp hx]
    · simp [updHeap, Function.update_of_ne e, h.kheap x hx]
  · obtain ⟨h1, h2⟩ := h.asids x hne hr
    refine ⟨h1, fun r hr' => ?_⟩
    obtain ⟨h3, h4⟩ := h2 r hr'
    by_cases e : r = p
    · subst e
      have e1 : asidPoolOfX (updHeap s r (.archObj (.asidPool (Function.update q i v)))) r = some (Function.update q i v) := by
        simp [asidPoolOfX]
      have e2 : asidPoolOfX (updHeap t r (.archObj (.asidPool (Function.update q' i v)))) r = some (Function.update q' i v) := by
        simp [asidPoolOfX]
      rw [e1, e2]
      refine ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩, fun a b ha hb => ?_⟩
      cases ha
      cases hb
      have hqq : q (asidLowBitsOf x) = q' (asidLowBitsOf x) :=
        h4 q q' (by simp [asidPoolOfX, hq]) (by simp [asidPoolOfX, hq'])
      by_cases ei : asidLowBitsOf x = i
      · rw [ei]; simp
      · rw [Function.update_of_ne ei, Function.update_of_ne ei]; exact hqq
    · have n1 : asidPoolOfX (updHeap s p (.archObj (.asidPool (Function.update q i v)))) r = asidPoolOfX s r := by
        simp [asidPoolOfX, updHeap, Function.update_of_ne e]
      have n2 : asidPoolOfX (updHeap t p (.archObj (.asidPool (Function.update q' i v)))) r = asidPoolOfX t r := by
        simp [asidPoolOfX, updHeap, Function.update_of_ne e]
      rw [n1, n2]
      exact ⟨h3, h4⟩

theorem storeAsidPoolEntry_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (pool : ObjRef) (asid : Asid) (base : Option ObjRef) :
    ERun aag l (storeAsidPoolEntry pool asid base : SMonad DetExt Unit) s t := by
  intro x hx y hy
  unfold storeAsidPoolEntry at hx hy
  obtain ⟨y1, h1, hx1⟩ := bind_mem hx
  obtain ⟨z1, g1, hy1⟩ := bind_mem hy
  obtain ⟨hk, e1⟩ := getAsidPool_mem h1
  obtain ⟨hk', e1'⟩ := getAsidPool_mem g1
  obtain ⟨y2, h2, hx2⟩ := bind_mem hx1
  obtain ⟨z2, g2, hy2⟩ := bind_mem hy1
  have e2 := pure_mem h2
  have e2' := pure_mem g2
  subst e2 e2'
  unfold setAsidPool at hx2 hy2
  obtain ⟨o, -, ex⟩ := setObject_memC hx2
  obtain ⟨o', -, ey⟩ := setObject_memC hy2
  subst ex ey
  have es : y1.2 = s := e1
  have et : z1.2 = t := e1'
  simp only [es, et]
  exact ⟨trivial, { hI with states := fun d hd => xca_states (hI.states d hd) hk hk' _ _ },
    fun hc => xca_states (hA hc) hk hk' _ _⟩

theorem setCapRR {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (c : Cap)
    {slot : CslotPtr} (hs : aag.canRead slot.1) : ERun aag l (setCap c slot : SMonad DetExt Unit) s t :=
  fun _ hx _ hy => ⟨Subsingleton.elim _ _, xci_setCap hI hA hs hx hy⟩

theorem getCapRR {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    {slot : CslotPtr} (hs : aag.canRead slot.1) : ERun aag l (getCap slot : SMonad DetExt Cap) s t := by
  intro x hx y hy
  obtain ⟨e, ex, ey⟩ := getCap_pair hI hA hs hx hy
  rw [ex, ey]
  exact ⟨e, hI, hA⟩

/-- **`invoke_asid_pool_reads_respects`**. -/
theorem asidPool_rr {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (asid : Asid) (pool : ObjRef) {ct : CslotPtr} (hs : aag.canRead ct.1) :
    ERun aag l (performAsidPoolInvocation (.assign asid pool ct) : SMonad DetExt Unit) s t := by
  unfold performAsidPoolInvocation
  refine rr_bind (getCapRR hI hA hs) (fun c s1 t1 _ _ hI1 hA1 => ?_)
  intro x hx y hy
  split at hx
  · rename_i b m
    first | dsimp only at hy | skip
    exact (rr_bind (setCapRR hI1 hA1 _ hs) (fun _ s2 t2 _ _ hI2 hA2 => storeAsidPoolEntry_rr hI2 hA2 _ _ _)) x hx y hy
  · simp [NonDet.fail] at hx

end

end Fl4Proofs.P4
