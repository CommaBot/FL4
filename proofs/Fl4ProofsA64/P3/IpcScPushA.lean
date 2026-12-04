/-
P3 (AArch64): reply-stack push and migration-free SC donation.

IPC owns the NEXT and PREV words. The SC relation owns REPLY.
-/
import Fl4ProofsA64.P3.IpcScReplyA
import Fl4ProofsA64.P3.EpReplyPushA
import Fl4ProofsA64.P3.IpcScGlueA
import Fl4ProofsA64.P3.ScPopDonA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

/-- A reply ready to be placed on a call stack. -/
def ReplyIsolatedA (mem : U64 → U64) (C : Set U64) (stack : U64 → List U64) (r : U64) : Prop :=
  (∀ sc ∈ C, r ∉ stack sc) ∧ mem (rNextA r) = 0#u64 ∧ mem (rPrevA r) = 0#u64

/-- Adding an isolated reply preserves the list interpretation and the detached links. -/
theorem ReplyStackRelA.push {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    {sc r : U64} (hc : sc ∈ C) (hr : r ∈ R) (hR0 : ∀ d ∈ R, d ≠ 0#u64)
    (hi : ReplyIsolatedA mem C stack r)
    (hprev : ∀ d ∈ R, d ≠ r → mem' (rPrevA d) = mem (rPrevA d))
    (hnext : ∀ d ∈ R, d ≠ r → (stack sc).head? ≠ some d → mem' (rNextA d) = mem (rNextA d))
    (hhead : ∀ d, (stack sc).head? = some d → mem' (rNextA d) = r)
    (hprevR : mem' (rPrevA r) = (stack sc).headD 0#u64) (hnextR : mem' (rNextA r) = sc ||| 1#u64)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scRef sc) = some (.schedContext x n))
    (hk' : σ'.kheap (scRef sc) = some (.schedContext { x with scReplies := specPtr r :: x.scReplies } n))
    (hks : ∀ c ∈ C, c ≠ sc → σ'.kheap (scRef c) = σ.kheap (scRef c))
    {xr : Reply} (hkr' : σ'.kheap (specPtr r) = some (.reply { xr with replySc := some (scRef sc) }))
    (hkh : ∀ d x, (stack sc).head? = some d → σ'.kheap (specPtr d) = some (.reply x) → x.replySc = none)
    (hkd : ∀ d ∈ R, d ≠ r → (stack sc).head? ≠ some d → σ'.kheap (specPtr d) = σ.kheap (specPtr d)) :
    ReplyStackRelA mem' R C σ' scRef (Function.update stack sc (r :: stack sc)) := by
  let stack' := Function.update stack sc (r :: stack sc)
  have hnew : stack' sc = r :: stack sc := Function.update_self _ _ _
  have hother : ∀ q, q ≠ sc → stack' q = stack q := fun _ eq => Function.update_of_ne eq _ _
  obtain ⟨⟨y, k, hy, hlist⟩, hm, hnd, hw⟩ := h.stackRel sc hc
  rw [hk] at hy
  cases hy
  have hmem : ∀ d q, q ∈ C → d ∈ stack q → d ∈ stack sc → q = sc :=
    fun d q hq ha hb => h.unique q hq sc hc d ha hb
  have oldMember : ∀ q d, q ∈ C → d ∈ stack' q → (d = r ∧ q = sc) ∨ d ∈ stack q := by
    intro q d hq hd
    by_cases eq : q = sc
    · subst q
      rw [hnew] at hd
      exact (List.mem_cons.mp hd).imp (fun e => ⟨e, rfl⟩) id
    · exact Or.inr (hother q eq ▸ hd)
  change ReplyStackRelA mem' R C σ' scRef stack'
  refine ⟨fun q hq => ?_, fun q hq p hp d hd he => ?_, fun d hd x' hx' p => ?_, fun d hd hdet => ?_⟩
  · by_cases eq : q = sc
    · subst q
      rw [hnew]
      refine ⟨⟨_, n, hk', by rw [hlist]; rfl⟩, ?_, List.nodup_cons.mpr ⟨hi.1 sc hc, hnd⟩, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hr
        · exact hm d hd
      · intro i hidx
        cases i with
        | zero =>
          refine ⟨?_, hnextR⟩
          change mem' (rPrevA r) = (r :: stack sc).getD 1 0#u64
          rw [hprevR]
          cases stack sc <;> rfl
        | succ j =>
          have hj : j < (stack sc).length := by simpa using hidx
          have hdj := hm _ (List.getElem_mem hj)
          have hn : (stack sc)[j] ≠ r := fun e => hi.1 sc hc (e ▸ List.getElem_mem hj)
          have ha : (stack sc).head? = some (stack sc)[0] := by
            rw [List.head?_eq_getElem?]
            exact List.getElem?_eq_getElem (by omega)
          obtain ⟨v, w⟩ := hw j hj
          refine ⟨?_, ?_⟩
          · change mem' (rPrevA (stack sc)[j]) = (r :: stack sc).getD (j + 2) 0#u64
            rw [hprev _ hdj hn, v]
            rfl
          · change mem' (rNextA (stack sc)[j]) = (r :: stack sc).getD j 0#u64
            cases j with
            | zero => rw [hhead _ ha]; rfl
            | succ j =>
              have hne : (stack sc).head? ≠ some (stack sc)[j + 1] := by
                rw [ha]
                intro e
                have bad := (List.nodup_iff_injective_get.mp hnd)
                  (a₁ := ⟨0, by omega⟩) (a₂ := ⟨j + 1, hj⟩) (Option.some.inj e)
                simp at bad
              rw [hnext _ hdj hn hne, w]
              rfl
    · rw [hother q eq]
      obtain ⟨⟨y, k, hy, hl⟩, hm, hnd, hw⟩ := h.stackRel q hq
      refine ⟨⟨y, k, (hks q hq eq).trans hy, hl⟩, hm, hnd, fun i hi' => ?_⟩
      have hm' := List.getElem_mem hi'
      have hn : (stack q)[i] ≠ r := fun e => hi.1 q hq (e ▸ hm')
      have hh : (stack sc).head? ≠ some (stack q)[i] := fun e => eq (hmem _ q hq hm' (List.mem_of_mem_head? e))
      rw [hprev _ (hm _ hm') hn, hnext _ (hm _ hm') hn hh]
      exact hw i hi'
  · rcases oldMember q d hq hd with ⟨rfl, rfl⟩ | a <;>
      rcases oldMember p d hp he with ⟨ed, rfl⟩ | b
    · rfl
    · exact (hi.1 p hp b).elim
    · subst d; exact (hi.1 q hq a).elim
    · exact h.unique q hq p hp d a b
  · by_cases ed : d = r
    · subst d
      rw [hkr'] at hx'
      cases hx'
      constructor
      · intro e
        cases e
        exact ⟨sc, hc, rfl, by rw [hnew]; rfl⟩
      · rintro ⟨q, hq, hqp, hh⟩
        by_cases eq : q = sc
        · subst q; rw [← hqp]
        · rw [hother q eq] at hh; exact (hi.1 q hq (List.mem_of_mem_head? hh)).elim
    · by_cases eh : (stack sc).head? = some d
      · rw [hkh d x' eh hx']
        constructor
        · intro e; cases e
        · rintro ⟨q, hq, -, hh⟩
          by_cases eq : q = sc
          · subst q; rw [hnew] at hh; simp at hh; exact (ed hh.symm).elim
          · rw [hother q eq] at hh
            exact (eq (hmem d q hq (List.mem_of_mem_head? hh) (List.mem_of_mem_head? eh))).elim
      · rw [hkd d hd ed eh] at hx'
        rw [h.owner d hd x' hx']
        constructor
        · rintro ⟨q, hq, hqp, hh⟩
          refine ⟨q, hq, hqp, ?_⟩
          by_cases eq : q = sc
          · subst q; exact (eh hh).elim
          · rw [hother q eq]; exact hh
        · rintro ⟨q, hq, hqp, hh⟩
          refine ⟨q, hq, hqp, ?_⟩
          by_cases eq : q = sc
          · subst q; rw [hnew] at hh; simp at hh; exact (ed hh.symm).elim
          · rw [hother q eq] at hh; exact hh
  · have hdR : d ≠ r := fun e => hdet sc hc (by rw [e, hnew]; simp)
    have oldDetached : ∀ a, (∀ q ∈ C, a ∉ stack' q) → ∀ q ∈ C, a ∉ stack q := by
      intro a h q hq ha
      apply h q hq
      by_cases eq : q = sc
      · subst q; rw [hnew]; exact List.mem_cons_of_mem _ ha
      · rw [hother q eq]; exact ha
    have stillDetached : ∀ a, (∀ q ∈ C, a ∉ stack q) → a ≠ r → ∀ q ∈ C, a ∉ stack' q := by
      intro a ha hne q hq h'
      rcases oldMember q a hq h' with ⟨e, -⟩ | b
      · exact hne e
      · exact ha q hq b
    have nh : ∀ a, (∀ q ∈ C, a ∉ stack q) → (stack sc).head? ≠ some a :=
      fun a ha hh => ha sc hc (List.mem_of_mem_head? hh)
    obtain ⟨hb, hn, hp⟩ := h.detached d hd (oldDetached d hdet)
    rw [hprev d hd hdR, hnext d hd hdR (nh d (oldDetached d hdet))]
    refine ⟨hb, fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨ha, hda, he⟩ := hn h0
      have hne : mem (rNextA d) ≠ r := by
        intro e
        rw [e, hi.2.2] at he
        exact hR0 d hd he.symm
      exact ⟨ha, stillDetached _ hda hne, (hprev _ ha hne).trans he⟩
    · obtain ⟨ha, hda, he⟩ := hp h0
      have hne : mem (rPrevA d) ≠ r := by
        intro e
        rw [e, hi.2.1] at he
        exact hR0 d hd he.symm
      exact ⟨ha, stillDetached _ hda hne, (hnext _ ha hne (nh _ hda)).trans he⟩


private theorem replyScKView (σ : State Unit) (r : ObjRef) (v : Option ObjRef) :
    KView σ (rscA σ r v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x hx
    rcases rscA_kheap σ r v p with h | ⟨rfl, y, hy, _⟩
    · exact h.trans hx
    · rw [hx] at hy; cases hy
  · intro p x hx
    rcases rscA_kheap σ r v p with h | ⟨rfl, y, hy, h'⟩
    · exact ⟨x, h.trans hx, rfl⟩
    · rw [hx] at hy; cases hy; exact ⟨_, h', rfl⟩
  · intro p x hx
    rcases rscA_kheap σ r v p with h | ⟨rfl, y, hy, _⟩
    · exact ⟨x, h.trans hx, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hx] at hy; cases hy
  · rw [rscA_fields]

private theorem unlinkHeadKView (σ : State Unit) (l : List ObjRef) : KView σ (unlHdA σ l) := by
  cases l with
  | nil => exact KView.refl _
  | cons p _ => exact replyScKView σ p none

private theorem scReplyListKView {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (l : List ObjRef) : KView σ (repStA σ p x n l) := by
  have keep : ∀ q (obj : KernelObject), σ.kheap q = some obj → (∀ y m, obj ≠ .schedContext y m) →
      (repStA σ p x n l).kheap q = some obj := by
    intro q obj ho hne
    apply (repStA_ne ?_).trans ho
    rintro rfl
    rw [hk] at ho
    exact hne _ _ (Option.some.inj ho.symm)
  exact ⟨fun q y hy => keep q _ hy (by intro _ _ e; cases e),
    fun q y hy => ⟨y, keep q _ hy (by intro _ _ e; cases e), rfl⟩,
    fun q y hy => ⟨y, keep q _ hy (by intro _ _ e; cases e), rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Binding the reply preserves the endpoint view of the state. -/
theorem bindStA_epView {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (r : ObjRef) : KView σ (bindStA σ p x n r) :=
  (unlinkHeadKView σ x.scReplies).trans
    ((scReplyListKView (unlHdA_sc.mpr hk) _).trans (replyScKView _ r (some p)))

/-- Popping the SC's reply list changes neither endpoint contents nor reply backlinks. -/
theorem popStA_epView {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (r : ObjRef) : KView σ (popStA σ p x n r) := by
  rw [popStA_def]
  apply (scReplyListKView hk x.scReplies.tail).trans
  apply KView.trans _ (replyScKView _ r none)
  cases x.scReplies.tail with
  | nil => exact KView.refl _
  | cons h t => exact replyScKView _ h (some p)

private theorem bindStA_keepTcb {σ : State Unit} {p r t : ObjRef} {x : SchedContext} {n : Nat} {xt : Tcb}
    (hk : σ.kheap p = some (.schedContext x n)) (ht : σ.kheap t = some (.tcb xt)) :
    (bindStA σ p x n r).kheap t = some (.tcb xt) := by
  have off : t ≠ p := by
    rintro rfl
    rw [hk] at ht
    cases ht
  have rkeep (s : State Unit) (q : ObjRef) (v : Option ObjRef) (h : s.kheap t = some (.tcb xt)) :
      (rscA s q v).kheap t = some (.tcb xt) := by
    rcases rscA_kheap s q v t with h' | ⟨rfl, y, hy, _⟩
    · exact h'.trans h
    · rw [h] at hy; cases hy
  rw [bindStA_def]
  apply rkeep
  rw [repStA_ne off]
  cases e : x.scReplies with
  | nil => exact ht
  | cons h l => exact rkeep σ h none ht

private theorem bindStKeepQueue {σ : State Unit} {p r : ObjRef} {x : SchedContext} {n : Nat} :
    (bindStA σ p x n r).readyQueues = σ.readyQueues ∧ (bindStA σ p x n r).releaseQueue = σ.releaseQueue := by
  have h (s : State Unit) (q : ObjRef) (o : Option ObjRef) :
      (rscA s q o).readyQueues = s.readyQueues ∧ (rscA s q o).releaseQueue = s.releaseQueue := by
    rw [rscA_fields]
    exact ⟨rfl, rfl⟩
  have hold : (unlHdA σ x.scReplies).readyQueues = σ.readyQueues ∧
      (unlHdA σ x.scReplies).releaseQueue = σ.releaseQueue := by
    cases x.scReplies with
    | nil => exact ⟨rfl, rfl⟩
    | cons q _ => exact h σ q none
  have hnew := h (repStA (unlHdA σ x.scReplies) p x n (r :: x.scReplies)) r (some p)
  exact ⟨hnew.1.trans hold.1, hnew.2.trans hold.2⟩

/-- Frame a reply stack through changes that preserve its links, SC lists and spec reply owners. -/
theorem ReplyStackRelA.frame {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (h : ReplyStackRelA mem R C σ scRef stack)
    (hlink : ∀ r ∈ R, mem' (rNextA r) = mem (rNextA r) ∧ mem' (rPrevA r) = mem (rPrevA r))
    (hs : ∀ c ∈ C, ∀ x n, σ.kheap (scRef c) = some (.schedContext x n) →
      ∃ y k, σ'.kheap (scRef c) = some (.schedContext y k) ∧ y.scReplies = x.scReplies)
    (hr : ∀ r ∈ R, ∀ x', σ'.kheap (specPtr r) = some (.reply x') →
      ∃ x, σ.kheap (specPtr r) = some (.reply x) ∧ x'.replySc = x.replySc) :
    ReplyStackRelA mem' R C σ' scRef stack := by
  refine ⟨?_, h.unique, ?_, ?_⟩
  · intro sc hc
    obtain ⟨⟨x, n, hx, hl⟩, hm, hn, hw⟩ := h.stackRel sc hc
    obtain ⟨y, k, hy, e⟩ := hs sc hc x n hx
    refine ⟨⟨y, k, hy, e.trans hl⟩, hm, hn, fun i hi => ?_⟩
    have ha := hlink _ (hm _ (List.getElem_mem hi))
    rw [ha.1, ha.2]
    exact hw i hi
  · intro r hrR x' hx' p
    obtain ⟨x, hx, eq⟩ := hr r hrR x' hx'
    rw [eq]
    exact h.owner r hrR x hx p
  · intro r hrR hd
    obtain ⟨hbit, hn, hp⟩ := h.detached r hrR hd
    rw [(hlink r hrR).1, (hlink r hrR).2]
    refine ⟨hbit, fun e => ?_, fun e => ?_⟩
    · obtain ⟨hq, hqD, he⟩ := hn e
      exact ⟨hq, hqD, (hlink _ hq).2.trans he⟩
    · obtain ⟨hq, hqD, he⟩ := hp e
      exact ⟨hq, hqD, (hlink _ hq).1.trans he⟩


private theorem unlinkHeadAway {σ : State Unit} {l : List ObjRef} {p : ObjRef}
    (hne : l.head? ≠ some p) : (unlHdA σ l).kheap p = σ.kheap p := by
  cases l with
  | nil => rfl
  | cons q _ =>
    exact rscA_ne none (fun e => hne (by simp [e]))

theorem bindStA_pushStack {R C : Set U64} {mem mem' : U64 → U64} {σ : State Unit}
    {scRef : U64 → ObjRef} {stack : U64 → List U64} (H : ReplyStackRelA mem R C σ scRef stack)
    {sc r : U64} (hc : sc ∈ C) (hr : r ∈ R) (hR0 : ∀ d ∈ R, d ≠ 0#u64)
    (hi : ReplyIsolatedA mem C stack r)
    (hName : ∀ q ∈ C, q ≠ sc → scRef q ≠ scRef sc)
    (hprev : ∀ d ∈ R, d ≠ r → mem' (rPrevA d) = mem (rPrevA d))
    (hnext : ∀ d ∈ R, d ≠ r → (stack sc).head? ≠ some d → mem' (rNextA d) = mem (rNextA d))
    (hhead : ∀ d, (stack sc).head? = some d → mem' (rNextA d) = r)
    (hprevR : mem' (rPrevA r) = (stack sc).headD 0#u64) (hnextR : mem' (rNextA r) = sc ||| 1#u64)
    {x : SchedContext} {n : Nat} (hk : σ.kheap (scRef sc) = some (.schedContext x n))
    {xr : Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hRep : ∀ d ∈ R, ∃ xd, σ.kheap (specPtr d) = some (.reply xd)) :
    ReplyStackRelA mem' R C (bindStA σ (scRef sc) x n (specPtr r)) scRef
      (Function.update stack sc (r :: stack sc)) := by
  obtain ⟨⟨y, k, hy, hlist⟩, hm, _, _⟩ := H.stackRel sc hc
  rw [hk] at hy
  cases hy
  have hdistinct (q : U64) (hq : q ∈ R) : specPtr q ≠ scRef sc := by
    obtain ⟨z, hz⟩ := hRep q hq
    intro e
    rw [e, hk] at hz
    cases hz
  have hnotHead (q : U64) (hq : (stack sc).head? ≠ some q) :
      x.scReplies.head? ≠ some (specPtr q) := by
    rw [hlist, List.head?_map]
    intro e
    cases eq : (stack sc).head? with
    | none => simp [eq] at e
    | some d =>
      have h := specPtr_inj (by simpa [eq] using e)
      exact hq (by rw [eq, h])
  have hnr : (stack sc).head? ≠ some r := fun e => hi.1 sc hc (List.mem_of_mem_head? e)
  have updateR : (repStA (unlHdA σ x.scReplies) (scRef sc) x n (specPtr r :: x.scReplies)).kheap (specPtr r) =
      some (.reply xr) := by
    rw [repStA_ne (hdistinct r hr), unlinkHeadAway (hnotHead r hnr)]
    exact hkr
  refine H.push hc hr hR0 hi hprev hnext hhead hprevR hnextR hk ?_ ?_ (xr := xr) ?_ ?_ ?_
  · rw [bindStA_def]
    have hne := (hdistinct r hr).symm
    rw [rscA_ne _ hne, repStA, updKSc_kheap, Function.update_self]
  · intro q hq hne
    obtain ⟨⟨z, k, hz, _⟩, _, _, _⟩ := H.stackRel q hq
    have hnr' : scRef q ≠ specPtr r := by intro e; rw [e, hkr] at hz; cases hz
    rw [bindStA_def, rscA_ne _ hnr', repStA_ne (hName q hq hne), unlHdA_sc.mpr hz, hz]
  · rw [bindStA_def, rscA_of updateR, updKSc_kheap, Function.update_self]
  · intro q xq hq hxq
    have hqR := hm q (List.mem_of_mem_head? hq)
    have hqr : specPtr q ≠ specPtr r := fun e => hnr (specPtr_inj e ▸ hq)
    have hhd : x.scReplies.head? = some (specPtr q) := by rw [hlist, List.head?_map, hq]; rfl
    obtain ⟨z, hz⟩ := hRep q hqR
    rw [bindStA_def, rscA_ne _ hqr, repStA_ne (hdistinct q hqR)] at hxq
    cases l : x.scReplies with
    | nil => simp [l] at hhd
    | cons p tail =>
      have eq : p = specPtr q := by simpa [l] using hhd
      rw [l, unlHdA_cons, eq, rscA_of hz, updKSc_kheap, Function.update_self] at hxq
      cases hxq
      rfl
  · intro q hq hqr hh
    rw [bindStA_def, rscA_ne _ (fun e => hqr (specPtr_inj e)), repStA_ne (hdistinct q hq),
      unlinkHeadAway (hnotHead q hh)]



section SpecDonation
open Fl4Spec

private def KeepsHeap {α : Type} (f : SMonad Unit α) : Prop :=
  ∀ σ σ' a, (a, σ') ∈ (f σ).1 → σ'.kheap = σ.kheap

private theorem keepHeapBind {α β : Type} {f : SMonad Unit α} {g : α → SMonad Unit β}
    (hf : KeepsHeap f) (hg : ∀ a, KeepsHeap (g a)) : KeepsHeap (f >>= g) := by
  rintro σ σ' b ⟨⟨a, s⟩, h₁, h₂⟩
  exact (hg a s σ' b h₂).trans (hf σ s a h₁)

private theorem keepHeapPure {α : Type} (a : α) : KeepsHeap (pure a) := by
  intro σ σ' b h
  have e : (b, σ') = (a, σ) := Set.mem_singleton_iff.mp h
  rw [show σ' = σ from congrArg Prod.snd e]

private theorem keepHeapModify (f : State Unit → State Unit) (he : ∀ σ, (f σ).kheap = σ.kheap) :
    KeepsHeap (NonDet.modify f) := by
  intro σ σ' a h
  have e : (a, σ') = ((), f σ) := Set.mem_singleton_iff.mp h
  rw [show σ' = f σ from congrArg Prod.snd e, he]

private theorem keepHeapGets {α : Type} (f : State Unit → α) : KeepsHeap (NonDet.gets f) :=
  fun σ σ' a h => keepHeapPure (f σ) σ σ' a h

private theorem keepHeapOpt {α : Type} (o : Option α) : KeepsHeap (NonDet.assertOpt o) := by
  cases o with
  | none => intro σ σ' a h; exact h.elim
  | some a => exact keepHeapPure a

private theorem keepHeapGetsThe {α : Type} (f : State Unit → Option α) : KeepsHeap (NonDet.getsThe f) :=
  fun σ => keepHeapOpt (f σ) σ

private theorem keepHeapAssert {p : Prop} [Decidable p] : KeepsHeap (NonDet.assert p) := by
  intro σ σ' a h
  exact congrArg (fun p : Unit × State Unit => p.2.kheap) h.2

private theorem keepHeapWhen {p : Prop} [Decidable p] {f : SMonad Unit Unit}
    (h : KeepsHeap f) : KeepsHeap (NonDet.when p f) := by
  unfold NonDet.when
  split_ifs
  · exact h
  · exact keepHeapPure ()

local macro "keep_reply_heap" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply keepHeapGetsThe
    | apply keepHeapGets
    | apply keepHeapPure
    | apply keepHeapOpt
    | apply keepHeapAssert
    | exact keepHeapModify _ (fun _ => rfl)
    | apply keepHeapWhen
    | refine keepHeapBind ?_ (fun _ => ?_))

private theorem rescheduleKeepsHeap : KeepsHeap (rescheduleRequired (Z := Unit)) := by
  unfold rescheduleRequired
  refine keepHeapBind (keepHeapGets _) fun act => ?_
  cases act <;>
    simp only [tcbSchedAction, getTcbQueue, setTcbQueue, threadGet, getScRefillSufficient, getScRefillReady,
      setSchedulerAction] <;>
    keep_reply_heap

private theorem testRescheduleKeepsHeap (f : ObjRef) : KeepsHeap (testReschedule (Z := Unit) f) := by
  have h := rescheduleKeepsHeap
  unfold testReschedule
  keep_reply_heap
  unfold NonDet.when
  split
  · exact h
  · exact keepHeapPure ()


/-- A donation from a caller outside the queues preserves every SC's reply list. -/
theorem donationKeepsReplyLists {σ σ' : State Unit} {p f t : ObjRef} {y : SchedContext} {k : Nat} {xf xt : Tcb}
    (hp : σ.kheap p = some (.schedContext y k)) (hy : y.scTcb = some f)
    (hf : σ.kheap f = some (.tcb xf)) (ht : σ.kheap t = some (.tcb xt)) (hft : f ≠ t)
    (hdom : xf.tcbDomain = 0) (hnq : NotQueued σ f)
    (h : ((), σ') ∈ (schedContextDonate (Z := Unit) p t σ).1)
    {q : ObjRef} {x : SchedContext} {n : Nat} (hk : σ.kheap q = some (.schedContext x n)) :
    ∃ x', σ'.kheap q = some (.schedContext x' n) ∧ x'.scReplies = x.scReplies := by
  have hget : getScObjRef (Z := Unit) SchedContext.scTcb p σ = ({(some f, σ)}, False) := by
    unfold getScObjRef
    rw [nd_bind_oneSc (getSchedContext_eqA hp), hy]
    rfl
  have hs : tcbSchedAction (Z := Unit) tcbSchedDequeue f σ = ({((), σ)}, False) := by
    rw [tcbSchedAction_eqA hf hdom]
    have hfilt : tcbSchedDequeue f (σ.readyQueues 0 xf.tcbPriority) = σ.readyQueues 0 xf.tcbPriority := by
      unfold tcbSchedDequeue
      exact List.filter_eq_self.mpr fun a ha => by
        have hne : f ≠ a := fun e => hnq.1 0 xf.tcbPriority (e ▸ ha)
        simpa using hne
    rw [hfilt, setRqA_selfA]
  unfold schedContextDonate at h
  rw [nd_bind_oneSc hget] at h
  simp only [NonDet.when] at h
  rw [if_pos (show (some f : Option ObjRef) ≠ none by simp)] at h
  have hpre : (do
      let f' ← NonDet.assertOpt (σ := State Unit) (some f)
      tcbSchedAction tcbSchedDequeue f'
      tcbReleaseRemove f'
      setTcbObjRef tcbSchedContextUpdate f' none
      testReschedule f' : SMonad Unit Unit) σ =
      testReschedule (Z := Unit) f (unbTStA σ f xf) := by
    rw [nd_bind_oneSc (show (NonDet.assertOpt (σ := State Unit) (some f)) σ = ({(f, σ)}, False) from rfl)]
    rw [nd_bind_oneSc hs, nd_bind_oneSc (tcbReleaseRemove_notA hnq.2)]
    exact nd_bind_oneSc (threadSet_eqSc _ hf) _
  change ∃ z ∈ ((do
    let f' ← NonDet.assertOpt (σ := State Unit) (some f)
    tcbSchedAction tcbSchedDequeue f'
    tcbReleaseRemove f'
    setTcbObjRef tcbSchedContextUpdate f' none
    testReschedule f' : SMonad Unit Unit) σ).1,
    ((), σ') ∈ ((do
      setScObjRef scTcbUpdate p (some t)
      setTcbObjRef tcbSchedContextUpdate t (some p) : SMonad Unit Unit) z.2).1 at h
  rw [hpre] at h
  obtain ⟨⟨_, s⟩, hres, hs'⟩ := h
  have hsk := testRescheduleKeepsHeap _ _ _ _ hres
  have old (q : ObjRef) (hq : q ≠ f) : s.kheap q = σ.kheap q := by
    rw [hsk, unbTStA_kheap, if_neg hq]
  have qoff : q ≠ f := by intro e; rw [e, hf] at hk; cases hk
  have poff : p ≠ f := by intro e; rw [e, hf] at hp; cases hp
  have ptoff : p ≠ t := by intro e; rw [e, ht] at hp; cases hp
  have hps := (old p poff).trans hp
  have hts : (updKSc s p (.schedContext { y with scTcb := some t } k)).kheap t = some (.tcb xt) := by
    rw [updKSc_kheap, Function.update_of_ne ptoff.symm, old t hft.symm, ht]
  change _ ∈ ((updateSchedContext p _ >>= _) s).1 at hs'
  rw [nd_bind_oneSc (updateSchedContext_eqA hps _)] at hs'
  change _ ∈ (threadSet _ t (updKSc s p (.schedContext { y with scTcb := some t } k))).1 at hs'
  rw [threadSet_eqSc _ hts] at hs'
  have heq : σ' = updKSc (updKSc s p (.schedContext { y with scTcb := some t } k))
      t (.tcb { xt with tcbSchedContext := some p }) :=
    congrArg Prod.snd (Set.mem_singleton_iff.mp hs')
  rw [heq, updKSc_kheap, Function.update_of_ne (by intro e; rw [e, ht] at hk; cases hk), updKSc_kheap]
  by_cases eq : q = p
  · subst q
    rw [hp] at hk
    cases hk
    rw [Function.update_self]
    exact ⟨_, rfl, rfl⟩
  · rw [Function.update_of_ne eq, old q qoff, hk]
    exact ⟨x, rfl, rfl⟩

end SpecDonation

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

theorem replyPrevPlaceA (P : EPlaced Z.T E R Bf) {r : U64} (hr : r ∈ R) :
    Aligned (rPrevA r) ∧ (rPrevA r).val = r.val + 8 := by
  have h := P.rep r hr
  have v := rPrevA_val ⟨h.1, h.2.2⟩
  exact ⟨by unfold Aligned; rw [v]; omega, v⟩

theorem replyNextPlaceA (P : EPlaced Z.T E R Bf) {r : U64} (hr : r ∈ R) :
    Aligned (rNextA r) ∧ (rNextA r).val = r.val + 16 := by
  have h := P.rep r hr
  have v := rNextA_val ⟨h.1, h.2.2⟩
  exact ⟨by unfold Aligned; rw [v]; omega, v⟩

theorem replyWordsApartA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) {r q : U64} (hr : r ∈ R) (hq : q ∈ R) (hne : r ≠ q) :
    r.val + 32 ≤ q.val ∨ q.val + 32 ≤ r.val := by
  simpa [ObjKindA.size] using H.place.apart r q _ _ (P.reply r hr) (P.reply q hq) hne

theorem replyLinkOffEp {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) {r b : U64} (hr : r ∈ R)
    (hl : r.val < b.val) (hh : b.val < r.val + 32) : ¬ EFoot Z.T E R Bf b := by
  rintro (⟨e, he, h⟩ | ⟨q, hq, h⟩ | ⟨t, ht, h | h⟩ | h)
  · have := PE.er e he r hr
    omega
  · have hne : r ≠ q := fun eq => hl.ne' (eq ▸ h)
    have := replyWordsApartA H P hr hq hne
    omega
  · have := PE.rt r hr t ht
    obtain ⟨lo, off⟩ := h
    unfold TOffN at off
    omega
  · have := PE.rt r hr t ht
    unfold TL at h
    omega
  · have := PE.br b h r hr
    omega

theorem writeLinkFrames {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) {r b v : U64} (hr : r ∈ R)
    (ha : Aligned b) (hl : r.val < b.val) (hh : b.val < r.val + 32) :
    SchedSRA st Z m κ (L.wr s b v) σ ∧ FootEq Z.T E R Bf (L.mem s) (L.mem (L.wr s b v)) := by
  have off := replyWordOffSchedA H.toSchedSRN P hr (Nat.le_of_lt hl) hh
  have hw := writesIn_wr (st := st) (s := s) (v := v) ha
  refine ⟨H.stable hw (fun a e => e ▸ off.1) (⟨SFixA.refl _, rfl, rfl, rfl, fun _ _ _ _ => rfl,
    fun _ x hx => ⟨x, hx, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx⟩,
    fun _ x hx => ⟨x, hx, rfl⟩⟩ : SStepA σ σ) ?_, ?_⟩
  · intro p x y hx hy
    rw [hx] at hy
    cases hy
    exact Or.inl ⟨rfl, id⟩
  · intro b' ha' hb
    exact hw.mem_eq ha' (fun e => replyLinkOffEp H.toSchedSRN P PE hr hl hh (e ▸ hb))

private theorem oldHeadWord {s : S} {σ : State Unit} (H : SchedSRA st Z m κ s σ)
    {stack : U64 → List U64} (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc : U64} (hc : sc ∈ Z.C) :
    L.mem s (scReplyA sc) = (stack sc).headD 0#u64 := by
  obtain ⟨x, n, hk, hrel⟩ := H.scr.sc sc hc
  obtain ⟨⟨y, k, hy, eq⟩, hm, _, _⟩ := HS.stackRel sc hc
  rw [hk] at hy; cases hy
  have he := hrel.reply
  rw [← scReplyA_eqS, eq] at he
  cases e : stack sc with
  | nil =>
    have hnone : optRefS (L.mem s (scReplyA sc)) = none := by simpa [e] using he.symm
    by_contra hn
    rw [List.headD_nil] at hn
    rw [optRefS_ne hn] at hnone
    cases hnone
  | cons r l =>
    have hne : L.mem s (scReplyA sc) ≠ 0#u64 := by
      intro h
      rw [h, optRefS_zero, e] at he
      cases he
    rw [optRefS_ne hne, e] at he
    exact (specPtr_inj (Option.some.inj he)).symm



theorem replyWriteKeepsVcpu {s : S} (PE : EPlaced Z.T E R Bf)
    {q b v t : U64} (hq : q ∈ R) (lo : q.val ≤ b.val) (hi : b.val < q.val + 32) (ha : Aligned b)
    (ht : t ∈ Z.T) :
    L.mem (L.wr s b v) (core.num.U64.wrapping_add t 3664#u64) =
      L.mem s (core.num.U64.wrapping_add t 3664#u64) := by
  have hT := PE.tcb t ht
  have hv : (core.num.U64.wrapping_add t 3664#u64).val = t.val + 3664 :=
    tfield_val hT (K := 3664#u64) (by decide)
  have := PE.rt q hq t ht
  exact L.mem_wr_ne ha (field_aligned (K := 3664#u64) hT (by decide) (by decide)) (by rw [hv]; omega)

private theorem replyHeadBeforePush {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {sc r : U64} (hc : sc ∈ Z.C) (hr : r ∈ R) :
    let old := (stack sc).headD 0#u64
    (if (old != 0#u64) = true then obj.Reply.set_next st old s r false else ok s) ⦃ s' =>
      SchedSRA st Z m κ s' σ ∧ FootEq Z.T E R Bf (L.mem s) (L.mem s') ∧
      (∀ d ∈ R, L.mem s' (rPrevA d) = L.mem s (rPrevA d)) ∧
      (∀ d ∈ R, (stack sc).head? ≠ some d → L.mem s' (rNextA d) = L.mem s (rNextA d)) ∧
      (∀ d, (stack sc).head? = some d → L.mem s' (rNextA d) = r) ∧
      (∀ t ∈ Z.T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) =
        L.mem s (core.num.U64.wrapping_add t 3664#u64)) ∧
      WritesIn st s s' (fun b => ∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ⦄ := by
  intro old
  obtain ⟨-, hm, -, -⟩ := HS.stackRel sc hc
  have hrEven : r.val % 2 = 0 := by have := (PE.rep r hr).1; omega
  cases eq : stack sc with
  | nil =>
    have ho : old = 0#u64 := by simp [old, eq]
    simp only [ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨H, Agree.rfl', fun _ _ => trivial, fun _ _ _ => trivial, (fun d e => by simp at e), fun _ _ => trivial,
      WritesIn.refl _ _⟩
  | cons q tail =>
    have ho : old = q := by simp [old, eq]
    have hq := hm q (by simp [eq])
    have hq0 : q ≠ 0#u64 := fun e => (PE.rep q hq).2.1 (by rw [e]; rfl)
    rw [ho, if_pos (bne_iff_ne.mpr hq0)]
    refine WP.spec_mono (obj.Reply.set_next.val0 s q r) ?_
    rintro s' rfl
    have val0 : (r &&& ~~~1#u64) ||| 0#u64 = r := by
      rw [mask1_of_even hrEven]
      apply eq_of_bv
      simp
    rw [val0]
    obtain ⟨ha, hv⟩ := replyNextPlaceA (Z := Z) PE hq
    obtain ⟨H1, F1⟩ := writeLinkFrames (v := r) H P PE hq ha (by omega) (by omega)
    refine ⟨H1, F1, ?_, ?_, ?_, fun t ht => replyWriteKeepsVcpu PE hq (by omega) (by omega) ha ht,
      (writesIn_wr ha).mono fun b hb => ⟨q, hq, by rw [hb]; omega, by rw [hb]; omega⟩⟩
    · intro d hd
      obtain ⟨hpa, hpv⟩ := replyPrevPlaceA (Z := Z) PE hd
      apply L.mem_wr_ne ha hpa
      by_cases e : q = d
      · subst d; omega
      · have := replyWordsApartA H.toSchedSRN P hq hd e; omega
    · intro d hd hn
      have hne : q ≠ d := by intro e; apply hn; simp [eq, e]
      obtain ⟨hna, hnv⟩ := replyNextPlaceA (Z := Z) PE hd
      have := replyWordsApartA H.toSchedSRN P hq hd hne
      exact L.mem_wr_ne ha hna (by omega)
    · intro d hd
      have e : q = d := by simpa [eq] using hd
      subst d
      exact L.mem_wr_same ha

/-- Concrete writes for pushing the reply onto the SC stack. -/
def replyBindProgramA (s : S) (sc r : U64) : Result S := do
  let old ← obj.Sc.reply st sc s
  let s1 ← if (old != 0#u64) = true then obj.Reply.set_next st old s r false else ok s
  let s2 ← obj.Reply.set_prev st r s1 old
  let s3 ← obj.Sc.set_reply st sc s2 r
  obj.Reply.set_next st r s3 sc true

/-- `bindReplyLinksA` with its write set: reply objects' words and MCS words. -/
theorem bindReplyLinksFpA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r) :
    replyBindProgramA (st := st) s sc r ⦃ s' =>
      ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
        let σ' := bindStA σ (scNameA m sc) x n (specPtr r)
        bindScReply (Z := Unit) (scNameA m sc) (specPtr r) σ = ({((), σ')}, False) ∧
        SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
        ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        (∀ t ∈ Z.T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) =
          L.mem s (core.num.U64.wrapping_add t 3664#u64)) ∧ SSzA σ σ' ∧
        WritesIn st s s' (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨
          MWrA (st := st) Z m σ s b) ⦄ := by
  have hR0 : ∀ q ∈ R, q ≠ 0#u64 := fun q hq e => (PE.rep q hq).2.1 (by rw [e]; rfl)
  obtain ⟨x, n, hk, hsc⟩ := H.scr.sc sc hc
  obtain ⟨xr, hkr, _⟩ := HE.reply r hr
  obtain ⟨⟨y, k, hy, hlist⟩, hm, _, _⟩ := HS.stackRel sc hc
  rw [hk] at hy
  cases hy
  have hRep : ∀ d ∈ R, ∃ xd, σ.kheap (specPtr d) = some (.reply xd) := by
    intro d hd
    obtain ⟨xd, hkd, _⟩ := HE.reply d hd
    exact ⟨xd, hkd⟩
  have hhead : ∀ q, x.scReplies.head? = some q → ∃ y, σ.kheap q = some (.reply y) := by
    intro q hq
    rw [hlist, List.head?_map] at hq
    cases e : (stack sc).head? with
    | none => simp [e] at hq
    | some d =>
      have eq : specPtr d = q := by simpa [e] using hq
      rw [← eq]
      exact hRep d (hm d (List.mem_of_mem_head? e))
  let old := (stack sc).headD 0#u64
  have hEven : old.val % 2 = 0 := by
    cases e : stack sc with
    | nil => simp [old, e]
    | cons q l =>
      have h := PE.rep q (hm q (by simp [e]))
      change ((stack sc).headD 0#u64).val % 2 = 0
      rw [e, List.headD_cons]
      omega
  have hscEven : sc.val % 2 = 0 := by
    have h := hsc.pl.align
    have hb : 2 ∣ 2 ^ (n + minSchedContextBits) :=
      dvd_pow_self 2 (by unfold minSchedContextBits; omega)
    exact Nat.mod_eq_zero_of_dvd (hb.trans (Nat.dvd_of_mod_eq_zero h))
  unfold replyBindProgramA
  refine WP.spec_bind (obj.Sc.reply.val s sc) ?_
  rintro v rfl
  rw [oldHeadWord H HS hc]
  refine WP.spec_bind (replyHeadBeforePush H P PE HS hc hr) ?_
  rintro s1 ⟨H1, F1, hP1, hN1, hH1, hV1, wh⟩
  refine WP.spec_bind (obj.Reply.set_prev.val s1 r old) ?_
  rintro s2 rfl
  rw [mask1_of_even hEven]
  obtain ⟨pa, pv⟩ := replyPrevPlaceA (Z := Z) PE hr
  obtain ⟨na, nv⟩ := replyNextPlaceA (Z := Z) PE hr
  obtain ⟨H2, F2⟩ := writeLinkFrames (v := old) H1 P PE hr pa (by omega) (by omega)
  refine WP.spec_bind (bind_sc_replyA H2 hc (hR0 r hr) hkr
    (fun y k h hky hh => by rw [hk] at hky; cases hky; exact hhead h hh)) ?_
  rintro s3 ⟨y, k, hky, hB, H3, w3, z3⟩
  rw [hk] at hky
  cases hky
  refine WP.spec_mono (obj.Reply.set_next.val1 s3 r sc) ?_
  rintro s4 rfl
  rw [mask1_of_even hscEven]
  obtain ⟨H4, F4⟩ := writeLinkFrames (v := sc ||| 1#u64) H3 P PE hr na (by omega) (by omega)
  have F3 : FootEq Z.T E R Bf (L.mem (L.wr s1 (rPrevA r) old)) (L.mem s3) :=
    (epFrameOfMcsA H2.toSchedSRN P
      (σ' := σ) ⟨w3, SKeepA.refl _, SSzA.refl _⟩ rfl).1
  have ws (d : U64) (hd : d ∈ R) (b : U64) (ha : Aligned b) (hl : d.val ≤ b.val) (hh : b.val < d.val + 32) :
      L.mem s3 b = L.mem (L.wr s1 (rPrevA r) old) b :=
    w3.mem_eq ha (replyWordOffSchedA H2.toSchedSRN P hd hl hh).2
  refine ⟨x, n, hk, hB, H4, HE.frame PE (F1.trans (F2.trans (F3.trans F4))) (bindStA_epView hk _), ?_, ?_, z3, ?_⟩
  · refine bindStA_pushStack HS hc hr hR0 hi (fun q hq hne hn => hne (H.scp.inj q hq sc hc hn))
      ?_ ?_ ?_ ?_ (L.mem_wr_same na) hk hkr hRep
    · intro d hd hne
      obtain ⟨da, dv⟩ := replyPrevPlaceA (Z := Z) PE hd
      have sep := replyWordsApartA H.toSchedSRN P hd hr hne
      rw [L.mem_wr_ne na da (by omega), ws d hd _ da (by omega) (by omega), L.mem_wr_ne pa da (by omega)]
      exact hP1 d hd
    · intro d hd hne hn
      obtain ⟨da, dv⟩ := replyNextPlaceA (Z := Z) PE hd
      have sep := replyWordsApartA H.toSchedSRN P hd hr hne
      rw [L.mem_wr_ne na da (by omega), ws d hd _ da (by omega) (by omega), L.mem_wr_ne pa da (by omega)]
      exact hN1 d hd hn
    · intro d hd
      have hdR := hm d (List.mem_of_mem_head? hd)
      have hne : d ≠ r := fun e => hi.1 sc hc (e ▸ List.mem_of_mem_head? hd)
      obtain ⟨da, dv⟩ := replyNextPlaceA (Z := Z) PE hdR
      have sep := replyWordsApartA H.toSchedSRN P hdR hr hne
      rw [L.mem_wr_ne na da (by omega), ws d hdR _ da (by omega) (by omega), L.mem_wr_ne pa da (by omega)]
      exact hH1 d hd
    · rw [L.mem_wr_ne na pa (by omega), ws r hr _ pa (by omega) (by omega), L.mem_wr_same pa]
  · intro t ht
    have ha := field_aligned (K := 3664#u64) (PE.tcb t ht) (by decide) (by decide)
    rw [replyWriteKeepsVcpu PE hr (by omega) (by omega) na ht,
      w3.mem_eq ha (vcpuWordOffMcsA H2.toSchedSRN ht),
      replyWriteKeepsVcpu PE hr (by omega) (by omega) pa ht, hV1 t ht]
  · have inR : ∀ (a : U64), a.val = r.val + 8 ∨ a.val = r.val + 16 → ∀ b : U64, b = a →
        (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ MWrA (st := st) Z m σ s b := fun a ha b hb =>
      Or.inl ⟨r, hr, by rw [hb]; omega, by rw [hb]; omega⟩
    have w1 : WritesIn st s (L.wr s1 (rPrevA r) old)
        (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ MWrA (st := st) Z m σ s b) :=
      (WritesIn.trans (st := st) wh (writesIn_wr (v := old) pa)).mono fun b h =>
        h.elim Or.inl (inR _ (Or.inl pv) b)
    have w2 : WritesIn st s s3
        (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨ MWrA (st := st) Z m σ s b) :=
      (WritesIn.trans (st := st) w1 w3).mono fun b h =>
        h.elim id fun h => Or.inr (mwr_back rfl rfl (SSzA.refl σ) w1.1 h)
    exact (WritesIn.trans (st := st) w2 (writesIn_wr na)).mono fun b h => h.elim id (inR _ (Or.inr nv) b)

/-- The three IPC link writes and the SC's REPLY write implement `bindScReply`. -/
theorem bindReplyLinksA {s : S} {σ : State Unit} {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r : U64} (hc : sc ∈ Z.C) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r) :
    replyBindProgramA (st := st) s sc r ⦃ s' =>
      ∃ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
        let σ' := bindStA σ (scNameA m sc) x n (specPtr r)
        bindScReply (Z := Unit) (scNameA m sc) (specPtr r) σ = ({((), σ')}, False) ∧
        SchedSRA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
        ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧
        (∀ t ∈ Z.T, L.mem s' (core.num.U64.wrapping_add t 3664#u64) =
          L.mem s (core.num.U64.wrapping_add t 3664#u64)) ⦄ :=
  WP.spec_mono (bindReplyLinksFpA H P PE HE HS hc hr hi) fun _ ⟨x, n, hk, hB, H', E', S', V, _, _⟩ =>
    ⟨x, n, hk, hB, H', E', S', V⟩


/-- The donation suffix of `reply_push`, following the caller block, with its write set (reply objects' words and
MCS words).

[S] The donor is on the current core and the destination already has the SC's
affinity. This makes migration a no-op. See `endpoint.rs:167–182`,
`ipc.rs:167–181`, `schedcontext.rs:65–78` and seL4 `schedcontext.c:320`.
-/
theorem replyPushDonateTailFpA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ : NotQueued σ (specPtr f))
    (hpost : ∀ σ', ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr d)) :
    (do let s1 ← replyBindProgramA (st := st) s sc r; schedcontext.donate st ar s1 a sc d) ⦃ out =>
      out.2 = a ∧ ∃ σ',
        ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
          schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) ∧
        IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧ KView σ σ' ∧
        WritesIn st s out.1 (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨
          MWrA (st := st) Z m σ s b) ⦄ := by
  refine WP.spec_bind (bindReplyLinksFpA H P PE HE HS hc hr hi) ?_
  rintro s1 ⟨x, n, hk, hbind, H1, E1, S1, V1, zb, wb⟩
  obtain ⟨xf, hxf, ef⟩ := H.sch.tcb f hf
  obtain ⟨xd, hxd, ed⟩ := H.sch.tcb d hd
  have hf1 := bindStA_keepTcb (r := specPtr r) hk hxf
  have hd1 := bindStA_keepTcb (r := specPtr r) hk hxd
  obtain ⟨yf, hyf, ef1⟩ := H1.sch.tcb f hf
  obtain ⟨yd, hyd, ed1⟩ := H1.sch.tcb d hd
  rw [hf1] at hyf
  cases hyf
  rw [hd1] at hyd
  cases hyd
  have scWord : L.mem s1 (scA f) = sc := by
    apply optScA_eq_of (m := m)
    · rw [← ef1, ef, hfs]
    · unfold optScA
      rw [if_neg hsc0]
      exact fun hn => hni.1 (Option.some.inj hn)
  have hdWord : L.mem s1 (scA d) = 0#u64 := by
    rw [hd0] at ed
    by_contra hn
    rw [ed] at ed1
    unfold optScA at ed1
    rw [if_neg hn] at ed1
    cases ed1
  have hon1 : L.mem s1 (affA f) = L.cpu s1 := by
    rw [H.aff_eq H1 hf hf, H.cpu_eq H1, hfon]
  have hmig1 : L.mem s1 (affA d) = L.mem s1 (scCoreA sc) := by
    rw [H.aff_eq H1 hd hd, H1.scCore sc hc, ← H.scCore sc hc, hmig]
  have hstall : smp.remote_tcb_stall st ar s1 a f = ok (s1, a) :=
    stall_keepA a (PE.tcb f hf) hon1 ((V1 f hf).trans hV) (WritesIn.refl (st := st) s1 (fun _ => False))
      (fun h => h) (fun h => h)
  have hqueues : NotQueued (bindStA σ (scNameA m sc) x n (specPtr r)) (specPtr f) := by
    obtain ⟨hrq, hrel⟩ := bindStKeepQueue (σ := σ) (p := scNameA m sc) (r := specPtr r) (x := x) (n := n)
    exact ⟨by rw [hrq]; exact hQ.1, by rw [hrel]; exact hQ.2⟩
  have hst1 : StEqA Z.T (L.mem s1) (bindStA σ (scNameA m sc) x n (specPtr r)) := by
    intro t ht xt hkt
    exact (E1.at_tcb ht hkt).st
  have hxfSc : xf.tcbSchedContext = some (scNameA m sc) := by
    rw [ef, hfs, optScA, if_neg hsc0]
    rfl
  obtain ⟨xs, ns, hs, ha⟩ := H1.scr.sc sc hc
  have scTcb : xs.scTcb = some (specPtr f) := by
    obtain ⟨y, k, hy, hb⟩ := H1.inv.back (specPtr f) xf _ hf1 hxfSc
    rw [hs] at hy
    cases hy
    exact hb
  have dom : xf.tcbDomain = 0 := by
    obtain ⟨y, hy, hdom, _⟩ := H1.rest.prio f hf
    rw [hf1] at hy
    cases hy
    exact hdom
  refine WP.spec_mono (sc_donate_fromA H1 hst1 a hc hsc0 hf scWord hd hdWord hfd hon1
    hqueues.1 hqueues.2 hstall hmig1 hni) ?_
  rintro out ⟨hArch, σ', Q', hD, HB, F⟩
  have specAll :
      ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
        schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) := by
    rw [nd_bind_oneSc hbind, hD]
  have hRes : ((), σ') ∈ (schedContextDonate (Z := Unit) (scNameA m sc) (specPtr d)
      (bindStA σ (scNameA m sc) x n (specPtr r))).1 := by rw [hD]; exact Set.mem_singleton _
  obtain ⟨FW, KW⟩ := epFrameOfMcsA H1.toSchedSRN P F
    (schedContextDonateKeepsUserMemory _ _ _ _ hRes)
  have wd : WritesIn st s out.1 (fun b => (∃ q ∈ R, q.val ≤ b.val ∧ b.val < q.val + 32) ∨
      MWrA (st := st) Z m σ s b) :=
    (WritesIn.trans (st := st) wb F.wr).mono fun b h => h.elim id fun h => Or.inr (mwr_back rfl rfl zb wb.1 h)
  refine ⟨hArch, σ', specAll, ⟨Q', Z.R, HB.toA (hpost σ' specAll)⟩, E1.frame PE FW KW, ?_,
    (bindStA_epView hk (specPtr r)).trans KW, wd⟩
  refine S1.frame ?_ (fun q _ y k hq => ?_) ?_
  · intro q hq
    have hn := replyNextPlaceA (Z := Z) PE hq
    have hp := replyPrevPlaceA (Z := Z) PE hq
    exact ⟨F.wr.mem_eq hn.1 (replyWordOffSchedA H1.toSchedSRN P hq (by omega) (by omega)).2,
      F.wr.mem_eq hp.1 (replyWordOffSchedA H1.toSchedSRN P hq (by omega) (by omega)).2⟩
  · obtain ⟨y', hq', ey⟩ := donationKeepsReplyLists hs scTcb hf1 hd1 (fun eq => hfd (specPtr_inj eq))
      dom hqueues hRes hq
    exact ⟨y', k, hq', ey⟩
  · intro q hq y hky
    obtain ⟨xq, hkq, _⟩ := E1.reply q hq
    have hkq' := F.keep.obj (specPtr q) (.reply xq) hkq (by intro _ _ e; cases e)
      (by intro _ e; cases e)
    rw [hkq'] at hky
    cases hky
    exact ⟨_, hkq, rfl⟩


/-- The donation suffix of `reply_push`, following the caller block (`replyPushDonateTailFpA` without the write
set). -/
theorem replyPushDonateTailViewA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc)) (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ : NotQueued σ (specPtr f))
    (hpost : ∀ σ', ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr d)) :
    (do let s1 ← replyBindProgramA (st := st) s sc r; schedcontext.donate st ar s1 a sc d) ⦃ out =>
      out.2 = a ∧ ∃ σ',
        ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
          schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) ∧
        IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ∧ KView σ σ' ⦄ :=
  WP.spec_mono (replyPushDonateTailFpA a H P PE HE HS hc hsc0 hr hi hf hd hfd hfs hd0 hfon hmig hV hni hQ hpost)
    fun _ ⟨ha, σ', h, H', E', S', V, _⟩ => ⟨ha, σ', h, H', E', S', V⟩

/-- Finish a migration-free donating reply push after the caller block. -/
theorem replyPushDonateTailA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : SchedSRA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack) {sc r f d : U64}
    (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hr : r ∈ R) (hi : ReplyIsolatedA (L.mem s) Z.C stack r)
    (hf : f ∈ Z.T) (hd : d ∈ Z.T) (hfd : f ≠ d) (hfs : L.mem s (scA f) = sc)
    (hd0 : L.mem s (scA d) = 0#u64) (hfon : L.mem s (affA f) = L.cpu s)
    (hmig : L.mem s (affA d) = L.mem s (scCoreA sc))
    (hV : L.mem s (core.num.U64.wrapping_add f 3664#u64) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hQ : NotQueued σ (specPtr f))
    (hpost : ∀ σ', ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
      schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) → RelIfBoundSc σ' (specPtr d)) :
    (do let s1 ← replyBindProgramA (st := st) s sc r; schedcontext.donate st ar s1 a sc d) ⦃ out =>
      out.2 = a ∧ ∃ σ',
        ((bindScReply (Z := Unit) (scNameA m sc) (specPtr r)) >>= fun _ =>
          schedContextDonate (scNameA m sc) (specPtr d)) σ = ({((), σ')}, False) ∧
        IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
        ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc (r :: stack sc)) ⦄ :=
  WP.spec_mono (replyPushDonateTailViewA a H P PE HE HS hc hsc0 hr hi hf hd hfd hfs hd0 hfon hmig hV hni hQ hpost)
    fun _ ⟨ha, σ', h, H', E', S', _⟩ => ⟨ha, σ', h, H', E', S'⟩

end Store

end

end Fl4ProofsA64.P3.Endp
