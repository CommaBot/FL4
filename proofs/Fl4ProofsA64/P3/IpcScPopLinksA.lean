/-
P3 (AArch64): reply-stack relation after popping, cutting or detaching a reply.
The list transformations follow x86 `ScCallPop` and `ScCallCut`.
-/
import Fl4ProofsA64.P3.IpcScPushA

open Aeneas Aeneas.Std
namespace Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P1 Fl4SpecA64
noncomputable section

private def Detached (C : Set U64) (Lst : U64 → List U64) (r : U64) : Prop :=
  ∀ sc ∈ C, r ∉ Lst sc

private theorem headBitEvenA {r : U64} (h : r.val % 2 = 0) : headBit r = false := by
  have eq : r &&& 1#u64 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (1#u64 : U64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [headBit, eq]

private theorem takeHeadA (l : List U64) {k : Nat} (hk : 1 ≤ k) : (l.take k).head? = l.head? := by
  cases l with
  | nil => simp
  | cons a l => obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl

private theorem nodupIdxA {l : List U64} (h : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (e : l[i] = l[j]) : i = j := by
  have := (List.nodup_iff_injective_get.1 h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (by simpa using e)
  simpa using this

/-- **The call-stack relation after a pop** of the head `r` of `sc`'s stack. -/
theorem ReplyStackRelA.pop {R C : Set U64} {m m' : U64 → U64} {σ σ' : State Unit} {scRef : U64 → ObjRef} {Lst : U64 → List U64}
    (h : ReplyStackRelA m R C σ scRef Lst) {sc r : U64} (hsc : sc ∈ C)
    {rest : List U64} (hL : Lst sc = r :: rest)
    (hmP : ∀ d ∈ R, d ≠ r → m' (rPrevA d) = m (rPrevA d))
    (hmN : ∀ d ∈ R, d ≠ r → rest.head? ≠ some d → m' (rNextA d) = m (rNextA d))
    (hmH : ∀ d, rest.head? = some d → m' (rNextA d) = sc ||| 1#u64)
    (hmPr : m' (rPrevA r) = 0#u64) (hmNr : m' (rNextA r) = 0#u64)
    {y : SchedContext} {n : Nat} (hk : σ.kheap (scRef sc) = some (.schedContext y n))
    (hk' : σ'.kheap (scRef sc) = some (.schedContext { y with scReplies := y.scReplies.tail } n))
    (hkq : ∀ q ∈ C, q ≠ sc → σ'.kheap (scRef q) = σ.kheap (scRef q))
    {xr : Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hkr' : σ'.kheap (specPtr r) = some (.reply { xr with replySc := none }))
    (hkh : ∀ d x, rest.head? = some d → σ.kheap (specPtr d) = some (.reply x) →
      σ'.kheap (specPtr d) = some (.reply { x with replySc := some (scRef sc) }))
    (hRep : ∀ d ∈ R, ∃ xd, σ.kheap (specPtr d) = some (.reply xd))
    (hkd : ∀ d ∈ R, d ≠ r → rest.head? ≠ some d → σ'.kheap (specPtr d) = σ.kheap (specPtr d)) :
    ReplyStackRelA m' R C σ' scRef (Function.update Lst sc rest) ∧
      ReplyIsolatedA m' C (Function.update Lst sc rest) r := by
  set Lst' := Function.update Lst sc rest
  have hL'sc : Lst' sc = rest := by simp [Lst']
  have hL'q : ∀ q, q ≠ sc → Lst' q = Lst q := fun q hq => by simp [Lst', hq]
  obtain ⟨⟨y0, n0, hk0, hy0⟩, hLR, hLnd, hLw⟩ := h.stackRel sc hsc
  rw [hk] at hk0; cases hk0
  rw [hL] at hLR hLnd hLw
  have hrrest : r ∉ rest := (List.nodup_cons.1 hLnd).1
  have hrestnd : rest.Nodup := (List.nodup_cons.1 hLnd).2
  have hmemsc : ∀ d q, q ∈ C → d ∈ Lst q → d ∈ r :: rest → q = sc := fun d q hq h1 h2 =>
    h.unique q hq sc hsc d h1 (by rw [hL]; exact h2)
  have hrq : ∀ q ∈ C, q ≠ sc → r ∉ Lst q := fun q hq hne h' => hne (hmemsc r q hq h' (by simp))
  have hdet_r : Detached C Lst' r := by
    intro q hq h'
    by_cases e : q = sc
    · subst e; rw [hL'sc] at h'; exact hrrest h'
    · rw [hL'q q e] at h'; exact hrq q hq e h'
  -- the old head is the only reply pointing to `sc`; old detached replies stay detached
  have hdetold : ∀ d, Detached C Lst d → Detached C Lst' d := by
    intro d hd q hq h'
    by_cases e : q = sc
    · subst e; rw [hL'sc] at h'; exact hd q hq (by rw [hL]; exact List.mem_cons_of_mem _ h')
    · rw [hL'q q e] at h'; exact hd q hq h'
  have hnh_det : ∀ d, Detached C Lst d → rest.head? ≠ some d := fun d hd h' =>
    hd sc hsc (by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h'))
  have hne_r_det : ∀ d, Detached C Lst d → d ≠ r := fun d hd e => hd sc hsc (by rw [hL, e]; simp)
  refine ⟨⟨fun q hq => ?_, fun q hq q' hq' d h1 h2 => ?_, fun d hd => ?_, fun d hd hdd => ?_⟩, ?_⟩
  · by_cases e : q = sc
    · subst e
      refine ⟨⟨_, n, hk', by rw [hL'sc, hy0, hL]; rfl⟩, ?_, ?_, ?_⟩
      · rw [hL'sc]; exact fun d hd => hLR d (List.mem_cons_of_mem _ hd)
      · rw [hL'sc]; exact hrestnd
      · rw [hL'sc]; intro i hi
        have hm := List.getElem_mem hi
        have hdR := hLR _ (List.mem_cons_of_mem _ hm)
        have hne : rest[i] ≠ r := fun e' => hrrest (e' ▸ hm)
        obtain ⟨g1, g2⟩ := hLw (i + 1) (by simp; omega)
        refine ⟨?_, ?_⟩
        · rw [hmP _ hdR hne]; simpa using g1
        · cases i with
          | zero =>
            rw [hmH _ (by rw [List.head?_eq_getElem?]; exact List.getElem?_eq_getElem hi)]
          | succ j =>
            have hnh : rest.head? ≠ some rest[j + 1] := by
              intro e'
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at e'
              have := (List.nodup_iff_injective_get.1 hrestnd) (a₁ := ⟨j + 1, hi⟩) (a₂ := ⟨0, by omega⟩)
                (by simpa using (Option.some.inj e').symm)
              simp at this
            rw [hmN _ hdR hne hnh]; simpa using g2
    · rw [hL'q q e]
      obtain ⟨⟨yq, nq, hkq0, hyq⟩, hqR, hqnd, hqw⟩ := h.stackRel q hq
      refine ⟨⟨yq, nq, by rw [hkq q hq e]; exact hkq0, hyq⟩, hqR, hqnd,
        fun i hi => ?_⟩
      have hm := List.getElem_mem hi
      have hne : (Lst q)[i] ≠ r := fun e' => hrq q hq e (e' ▸ hm)
      have hnh : rest.head? ≠ some (Lst q)[i] := fun e' =>
        e (hmemsc _ q hq hm (List.mem_cons_of_mem _ (List.mem_of_mem_head? e')))
      rw [hmP _ (hqR _ hm) hne, hmN _ (hqR _ hm) hne hnh]; exact hqw i hi
  · have g : ∀ q, q ∈ C → d ∈ Lst' q → d ∈ Lst q := fun q hq hdq => by
      by_cases e : q = sc
      · subst e; rw [hL'sc] at hdq; rw [hL]; exact List.mem_cons_of_mem _ hdq
      · rw [hL'q q e] at hdq; exact hdq
    exact h.unique q hq q' hq' d (g q hq h1) (g q' hq' h2)
  · intro x' hx' p
    obtain ⟨x, hkx⟩ := hRep d hd
    have hxs := h.owner d hd x hkx
    by_cases e : d = r
    · subst e
      rw [hkr] at hkx; cases hkx
      rw [hkr'] at hx'
      cases hx'
      refine ⟨fun hp => (by cases hp), fun ⟨q, hq, _, hhd⟩ => ?_⟩
      exact absurd (List.mem_of_mem_head? hhd) (hdet_r q hq)
    · by_cases eh : rest.head? = some d
      · rw [hkh d x eh hkx] at hx'
        cases hx'
        refine ⟨fun hp => ?_, fun ⟨q, hq, hqp, hhd⟩ => ?_⟩
        · cases hp; exact ⟨sc, hsc, rfl, by rw [hL'sc]; exact eh⟩
        · by_cases e' : q = sc
          · subst e'; rw [hqp]
          · rw [hL'q q e'] at hhd
            exact absurd (hmemsc d q hq (List.mem_of_mem_head? hhd)
              (List.mem_cons_of_mem _ (List.mem_of_mem_head? eh))) e'
      · rw [hkd d hd e eh, hkx] at hx'
        cases hx'
        rw [hxs p]
        constructor
        · rintro ⟨q, hq, hqp, hhd⟩
          refine ⟨q, hq, hqp, ?_⟩
          by_cases e' : q = sc
          · subst e'; rw [hL] at hhd; simp at hhd; exact absurd hhd.symm e
          · rw [hL'q q e']; exact hhd
        · rintro ⟨q, hq, hqp, hhd⟩
          refine ⟨q, hq, hqp, ?_⟩
          by_cases e' : q = sc
          · subst e'; rw [hL'sc] at hhd; exact absurd hhd eh
          · rw [hL'q q e'] at hhd; exact hhd
  · by_cases e : d = r
    · subst e
      rw [hmNr, hmPr]
      exact ⟨rfl, fun h' => absurd rfl h', fun h' => absurd rfl h'⟩
    · -- an old detached reply
      have hdo : Detached C Lst d := by
        intro q hq hdq
        by_cases e' : q = sc
        · subst e'
          rw [hL] at hdq
          rcases List.mem_cons.1 hdq with rfl | hdq
          · exact e rfl
          · exact hdd q hq (by rw [hL'sc]; exact hdq)
        · exact hdd q hq (by rw [hL'q q e']; exact hdq)
      obtain ⟨t1, t2, t3⟩ := h.detached d hd hdo
      rw [hmP d hd e, hmN d hd e (hnh_det d hdo)]
      refine ⟨t1, fun hne => ?_, fun hne => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := t2 hne
        exact ⟨g1, hdetold _ g2, by rw [hmP _ g1 (hne_r_det _ g2)]; exact g3⟩
      · obtain ⟨g1, g2, g3⟩ := t3 hne
        exact ⟨g1, hdetold _ g2, by rw [hmN _ g1 (hne_r_det _ g2) (hnh_det _ g2)]; exact g3⟩
  · exact ⟨hdet_r, hmNr, hmPr⟩

/-- **The call-stack relation after splicing out a detached reply** `r`. -/
theorem ReplyStackRelA.detachedSplice {R C : Set U64} {m m' : U64 → U64} {σ : State Unit} {scRef : U64 → ObjRef} {Lst : U64 → List U64}
    (h : ReplyStackRelA m R C σ scRef Lst) (hR0 : ∀ d ∈ R, d ≠ 0#u64) {r : U64} (hr : r ∈ R)
    (hdet : Detached C Lst r)
    (hmP : ∀ d ∈ R, d ≠ r → d ≠ m (rNextA r) → m' (rPrevA d) = m (rPrevA d))
    (hmN : ∀ d ∈ R, d ≠ r → d ≠ m (rPrevA r) → m' (rNextA d) = m (rNextA d))
    (hmPn : m (rNextA r) ≠ 0#u64 → m' (rPrevA (m (rNextA r))) = 0#u64)
    (hmNp : m (rPrevA r) ≠ 0#u64 → m' (rNextA (m (rPrevA r))) = 0#u64)
    (hmPr : m' (rPrevA r) = 0#u64) (hmNr : m' (rNextA r) = 0#u64) :
    ReplyStackRelA m' R C σ scRef Lst ∧ ReplyIsolatedA m' C Lst r := by
  obtain ⟨t1, t2, t3⟩ := h.detached r hr hdet
  have hnLive : ∀ q ∈ C, ∀ d ∈ Lst q, d ≠ m (rNextA r) := by
    intro q hq d hd e
    have hR := (h.stackRel q hq).2.1 d hd
    exact (t2 (fun h0 => hR0 d hR (e.trans h0))).2.1 q hq (e ▸ hd)
  have hpLive : ∀ q ∈ C, ∀ d ∈ Lst q, d ≠ m (rPrevA r) := by
    intro q hq d hd e
    have hR := (h.stackRel q hq).2.1 d hd
    exact (t3 (fun h0 => hR0 d hR (e.trans h0))).2.1 q hq (e ▸ hd)
  -- `r`'s neighbours are detached, so not live
  refine ⟨⟨fun q hq => ?_, h.unique, h.owner, fun d hd hdd => ?_⟩, hdet, hmNr, hmPr⟩
  · obtain ⟨hk, hqR, hqnd, hqw⟩ := h.stackRel q hq
    refine ⟨hk, hqR, hqnd, fun i hi => ?_⟩
    have hm := List.getElem_mem hi
    have hnr : (Lst q)[i] ≠ r := fun e => hdet q hq (e ▸ hm)
    rw [hmP _ (hqR _ hm) hnr (hnLive q hq _ hm), hmN _ (hqR _ hm) hnr (hpLive q hq _ hm)]; exact hqw i hi
  · by_cases e : d = r
    · subst e; rw [hmNr, hmPr]; exact ⟨rfl, fun h' => absurd rfl h', fun h' => absurd rfl h'⟩
    obtain ⟨s1, s2, s3⟩ := h.detached d hd hdd
    refine ⟨?_, fun hne => ?_, fun hne => ?_⟩
    · by_cases ep : d = m (rPrevA r)
      · rw [ep, hmNp (fun h0 => hR0 d hd (ep.trans h0))]; rfl
      · rw [hmN d hd e ep]; exact s1
    · by_cases ep : d = m (rPrevA r)
      · rw [ep, hmNp (fun h0 => hR0 d hd (ep.trans h0))] at hne; exact absurd rfl hne
      rw [hmN d hd e ep] at hne ⊢
      obtain ⟨g1, g2, g3⟩ := s2 hne
      -- the next of `d` is not `r` (else `d` would be `r`'s previous)
      have hnr : m (rNextA d) ≠ r := fun h' => ep (by rw [h'] at g3; exact g3.symm)
      have hnn : m (rNextA d) ≠ m (rNextA r) := fun h' => by
        have := g3; rw [h'] at this
        have h2 := (t2 (fun h0 => hR0 _ g1 (h'.trans h0))).2.2
        exact e (this.symm.trans h2)
      exact ⟨g1, g2, by rw [hmP _ g1 hnr hnn]; exact g3⟩
    · by_cases en : d = m (rNextA r)
      · rw [en, hmPn (fun h0 => hR0 d hd (en.trans h0))] at hne; exact absurd rfl hne
      rw [hmP d hd e en] at hne ⊢
      obtain ⟨g1, g2, g3⟩ := s3 hne
      have hnr : m (rPrevA d) ≠ r := fun h' => en (by rw [h'] at g3; exact g3.symm)
      have hnp : m (rPrevA d) ≠ m (rPrevA r) := fun h' => by
        have := g3; rw [h'] at this
        have h2 := (t3 (fun h0 => hR0 _ g1 (h'.trans h0))).2.2
        exact e (this.symm.trans h2)
      exact ⟨g1, g2, by rw [hmN _ g1 hnr hnp]; exact g3⟩

/-- **The call-stack relation after cutting a stack** at its `k`-th reply `r`
(`k ≥ 1`): the newer replies stay, `r` and the older ones are detached. -/
theorem ReplyStackRelA.cut {R C : Set U64} {m m' : U64 → U64} {σ σ' : State Unit} {scRef : U64 → ObjRef} {Lst : U64 → List U64}
    (h : ReplyStackRelA m R C σ scRef Lst) (hEv : ∀ d ∈ R, d.val % 2 = 0) {sc : U64} (hsc : sc ∈ C)
    {k : Nat} (hk1 : 1 ≤ k) (hkl : k < (Lst sc).length)
    (hmP : ∀ d ∈ R, d ≠ (Lst sc)[k] → d ≠ (Lst sc)[k - 1] → m' (rPrevA d) = m (rPrevA d))
    (hmN : ∀ d ∈ R, d ≠ (Lst sc)[k] → (∀ h : k + 1 < (Lst sc).length, d ≠ (Lst sc)[k + 1]) →
      m' (rNextA d) = m (rNextA d))
    (hmPn : m' (rPrevA (Lst sc)[k - 1]) = 0#u64)
    (hmNo : ∀ h : k + 1 < (Lst sc).length, m' (rNextA (Lst sc)[k + 1]) = 0#u64)
    (hmPr : m' (rPrevA (Lst sc)[k]) = 0#u64) (hmNr : m' (rNextA (Lst sc)[k]) = 0#u64)
    {y : SchedContext} {n : Nat} (hky : σ.kheap (scRef sc) = some (.schedContext y n))
    (hk' : σ'.kheap (scRef sc) = some (.schedContext { y with scReplies := ((Lst sc).take k).map specPtr } n))
    (hName : ∀ q ∈ C, q ≠ sc → scRef q ≠ scRef sc)
    (hRep : ∀ d ∈ R, ∃ xd, σ.kheap (specPtr d) = some (.reply xd))
    (hko : ∀ q, q ≠ (scRef sc) → σ'.kheap q = σ.kheap q) :
    ReplyStackRelA m' R C σ' scRef (Function.update Lst sc ((Lst sc).take k)) ∧
      ReplyIsolatedA m' C (Function.update Lst sc ((Lst sc).take k)) (Lst sc)[k] := by
  set Lst' := Function.update Lst sc ((Lst sc).take k)
  have hL'sc : Lst' sc = (Lst sc).take k := by simp [Lst']
  have hL'q : ∀ q, q ≠ sc → Lst' q = Lst q := fun q hq => by simp [Lst', hq]
  obtain ⟨⟨y0, n0, hk0, hy0⟩, hLR, hLnd, hLw⟩ := h.stackRel sc hsc
  rw [hky] at hk0; cases hk0
  have hmemL : ∀ i (hi : i < (Lst sc).length), (Lst sc)[i] ∈ Lst sc := fun i hi => List.getElem_mem hi
  have hRL : ∀ i (hi : i < (Lst sc).length), (Lst sc)[i] ∈ R := fun i hi => hLR _ (hmemL i hi)
  have hinj : ∀ i j (hi : i < (Lst sc).length) (hj : j < (Lst sc).length), (Lst sc)[i] = (Lst sc)[j] → i = j :=
    fun i j hi hj e => nodupIdxA hLnd hi hj e
  have hneI : ∀ i j (hi : i < (Lst sc).length) (hj : j < (Lst sc).length), i ≠ j → (Lst sc)[i] ≠ (Lst sc)[j] :=
    fun i j hi hj hne e => hne (hinj i j hi hj e)
  -- other stacks hold none of `L`
  have hother : ∀ q ∈ C, q ≠ sc → ∀ d ∈ Lst q, d ∉ Lst sc := fun q hq hne d hd hdL =>
    hne (h.unique q hq sc hsc d hd hdL)
  -- the cut-off replies
  have hdetL : ∀ j (hj : j < (Lst sc).length), k ≤ j → Detached C Lst' (Lst sc)[j] := by
    intro j hj hkj q hq hdq
    by_cases e : q = sc
    · subst q; rw [hL'sc] at hdq
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hdq
      rw [List.getElem_take] at hie
      have := hinj i j (by simp at hi; omega) hj hie
      simp at hi; omega
    · rw [hL'q q e] at hdq; exact hother q hq e _ hdq (hmemL j hj)
  have hdetold : ∀ d, Detached C Lst d → Detached C Lst' d := by
    intro d hd q hq h'
    by_cases e : q = sc
    · subst q; rw [hL'sc] at h'; exact hd sc hq (List.mem_of_mem_take h')
    · rw [hL'q q e] at h'; exact hd q hq h'
  have hdet_ne : ∀ d, Detached C Lst d → ∀ j (hj : j < (Lst sc).length), d ≠ (Lst sc)[j] := fun d hd j hj e =>
    hd sc hsc (e ▸ hmemL j hj)
  refine ⟨⟨fun q hq => ?_, fun q hq q' hq' d h1 h2 => ?_, fun d hd => ?_, fun d hd hdd => ?_⟩, ?_⟩
  · by_cases e : q = sc
    · subst q
      refine ⟨⟨_, n, hk', by rw [hL'sc]⟩, ?_, ?_, ?_⟩
      · rw [hL'sc]; exact fun d hd => hLR d (List.mem_of_mem_take hd)
      · rw [hL'sc]; exact hLnd.sublist (List.take_sublist _ _)
      · rw [hL'sc]; intro i hi
        have hik : i < k := by simp at hi; omega
        have hiL : i < (Lst sc).length := by omega
        rw [List.getElem_take]
        have hnr : (Lst sc)[i] ≠ (Lst sc)[k] := hneI i k hiL hkl (by omega)
        obtain ⟨g1, g2⟩ := hLw i hiL
        refine ⟨?_, ?_⟩
        · by_cases hi1 : i = k - 1
          · subst hi1; rw [hmPn]
            rw [List.getD_eq_default _ _ (by simp; omega)]
          · rw [hmP _ (hRL i hiL) hnr (hneI i (k - 1) hiL (by omega) hi1), g1,
              List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
        · rw [hmN _ (hRL i hiL) hnr (fun h' => hneI i (k + 1) hiL h' (by omega)), g2]
          cases i with
          | zero => rfl
          | succ j =>
            show (Lst sc).getD j 0#u64 = ((Lst sc).take k).getD j 0#u64
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
    · rw [hL'q q e]
      obtain ⟨⟨yq, nq, hkq0, hyq⟩, hqR, hqnd, hqw⟩ := h.stackRel q hq
      refine ⟨⟨yq, nq, by rw [hko _ (hName q hq e)]; exact hkq0, hyq⟩, hqR, hqnd,
        fun i hi => ?_⟩
      have hm := List.getElem_mem hi
      have hnL : ∀ j (hj : j < (Lst sc).length), (Lst q)[i] ≠ (Lst sc)[j] := fun j hj e' => hother q hq e _ hm (e' ▸ hmemL j hj)
      rw [hmP _ (hqR _ hm) (hnL k hkl) (hnL (k - 1) (by omega)),
        hmN _ (hqR _ hm) (hnL k hkl) (fun h' => hnL (k + 1) h')]
      exact hqw i hi
  · have g : ∀ q, q ∈ C → d ∈ Lst' q → d ∈ Lst q := fun q hq hdq => by
      by_cases e : q = sc
      · subst q; rw [hL'sc] at hdq; exact List.mem_of_mem_take hdq
      · rw [hL'q q e] at hdq; exact hdq
    exact h.unique q hq q' hq' d (g q hq h1) (g q' hq' h2)
  · intro x' hx' p
    obtain ⟨x, hkx⟩ := hRep d hd
    have hxs := h.owner d hd x hkx
    have hdsc : (specPtr d) ≠ (scRef sc) := fun e => by rw [e, hky] at hkx; cases hkx
    rw [hko _ hdsc, hkx] at hx'
    cases hx'
    rw [hxs p]
    have hhd : (Lst' sc).head? = (Lst sc).head? := by
      rw [hL'sc, takeHeadA _ hk1]
    constructor
    · rintro ⟨q, hq, hqp, hhq⟩
      refine ⟨q, hq, hqp, ?_⟩
      by_cases e : q = sc
      · subst q; rw [hhd]; exact hhq
      · rw [hL'q q e]; exact hhq
    · rintro ⟨q, hq, hqp, hhq⟩
      refine ⟨q, hq, hqp, ?_⟩
      by_cases e : q = sc
      · subst q; rw [hhd] at hhq; exact hhq
      · rw [hL'q q e] at hhq; exact hhq
  · by_cases hdL : d ∈ Lst sc
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdL
      have hkj : k ≤ j := by
        by_contra hlt
        exact hdd sc hsc (by rw [hL'sc]; exact List.mem_iff_getElem.2 ⟨j, by simp; omega, by rw [List.getElem_take]⟩)
      by_cases hjk : j = k
      · subst hjk
        rw [hmNr, hmPr]; exact ⟨rfl, fun h' => absurd rfl h', fun h' => absurd rfl h'⟩
      have hnr : (Lst sc)[j] ≠ (Lst sc)[k] := hneI j k hj hkl hjk
      have hnp : (Lst sc)[j] ≠ (Lst sc)[k - 1] := hneI j (k - 1) hj (by omega) (by omega)
      obtain ⟨g1, g2⟩ := hLw j hj
      rw [hmP _ (hRL j hj) hnr hnp, g1]
      by_cases hj1 : j = k + 1
      · subst hj1
        rw [hmNo hj]
        refine ⟨rfl, fun h' => absurd rfl h', fun hne => ?_⟩
        have hj2 : k + 2 < (Lst sc).length := by
          by_contra h''; rw [List.getD_eq_default _ _ (by omega)] at hne; exact hne rfl
        rw [List.getD_eq_getElem _ _ hj2]
        refine ⟨hRL _ hj2, hdetL _ hj2 (by omega), ?_⟩
        have := (hLw (k + 2) hj2).2
        dsimp only at this
        rw [hmN _ (hRL _ hj2) (hneI _ k hj2 hkl (by omega)) (fun h' => hneI _ (k + 1) hj2 h' (by omega)), this]
        rw [List.getD_eq_getElem _ _ hj]
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        dsimp only at g2
        rw [hmN _ (hRL _ hj) hnr (fun h' => hneI _ (k + 1) hj h' hj1), g2]
        show headBit ((Lst sc).getD j' 0#u64) = false ∧ _ ∧ _
        have hj' : j' < (Lst sc).length := by omega
        rw [List.getD_eq_getElem _ _ hj']
        refine ⟨headBitEvenA (hEv _ (hRL j' hj')), fun _ => ⟨hRL j' hj', hdetL j' hj' (by omega), ?_⟩, fun hne => ?_⟩
        · rw [hmP _ (hRL j' hj') (hneI j' k hj' hkl (by omega)) (hneI j' (k - 1) hj' (by omega) (by omega)),
            (hLw j' hj').1, List.getD_eq_getElem _ _ hj]
        · have hj2 : j' + 2 < (Lst sc).length := by
            by_contra h''; rw [List.getD_eq_default _ _ (by omega)] at hne; exact hne rfl
          rw [List.getD_eq_getElem _ _ hj2]
          refine ⟨hRL _ hj2, hdetL _ hj2 (by omega), ?_⟩
          have := (hLw (j' + 2) hj2).2
          dsimp only at this
          rw [hmN _ (hRL _ hj2) (hneI _ k hj2 hkl (by omega)) (fun h' => hneI _ (k + 1) hj2 h' (by omega)), this]
          rw [List.getD_eq_getElem _ _ hj]
    · -- an old detached reply
      have hdo : Detached C Lst d := by
        intro q hq hdq
        by_cases e : q = sc
        · subst q; exact hdL hdq
        · exact hdd q hq (by rw [hL'q q e]; exact hdq)
      obtain ⟨t1, t2, t3⟩ := h.detached d hd hdo
      rw [hmP d hd (hdet_ne d hdo k hkl) (hdet_ne d hdo (k - 1) (by omega)),
        hmN d hd (hdet_ne d hdo k hkl) (fun h' => hdet_ne d hdo (k + 1) h')]
      refine ⟨t1, fun hne => ?_, fun hne => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := t2 hne
        exact ⟨g1, hdetold _ g2, by rw [hmP _ g1 (hdet_ne _ g2 k hkl) (hdet_ne _ g2 (k - 1) (by omega))]; exact g3⟩
      · obtain ⟨g1, g2, g3⟩ := t3 hne
        exact ⟨g1, hdetold _ g2, by
          rw [hmN _ g1 (hdet_ne _ g2 k hkl) (fun h' => hdet_ne _ g2 (k + 1) h')]; exact g3⟩
  · exact ⟨hdetL k hkl (by omega), hmNr, hmPr⟩

end
end Fl4ProofsA64.P3.Endp
