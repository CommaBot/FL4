/-
P3 (AArch64): the reply-stack relation after `reply_remove_tcb` of the head reply.

**`ReplyStackRelA.popAll`**: unlike `reply_pop`, the older replies do not move up: the SC's
stack becomes empty and every reply below the removed head is detached.
**`takeWhileSpecPtrPA`**: cutting a mapped stack at its `k`-th entry takes the first `k`.

No named premise.
-/
import Fl4ProofsA64.P3.IpcScPopLinksA

open Aeneas Aeneas.Std
namespace Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P1 Fl4SpecA64
noncomputable section

theorem takeWhileSpecPtrPA (l : List U64) (hnd : l.Nodup) (k : Nat) (hk : k < l.length) :
    (l.map specPtr).takeWhile (fun x => decide (x ≠ specPtr l[k])) = (l.take k).map specPtr := by
  induction l generalizing k with
  | nil => simp at hk
  | cons d l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < l.length := by simpa using hk
      have hne : specPtr d ≠ specPtr l[k] := fun e =>
        (List.nodup_cons.1 hnd).1 (specPtr_inj e ▸ List.getElem_mem hk')
      simp only [List.map_cons, List.getElem_cons_succ, List.take_succ_cons]
      rw [List.takeWhile_cons_of_pos (by simpa using hne), ih (List.nodup_cons.1 hnd).2 k hk']

/-- **The call-stack relation after dropping the whole stack of `sc` from its head `r`.** -/
theorem ReplyStackRelA.popAll {R C : Set U64} {mem mem' : U64 → U64} {σ σ' : State Unit}
    {scRef : U64 → ObjRef} {Lst : U64 → List U64}
    (h : ReplyStackRelA mem R C σ scRef Lst) (hR0 : ∀ d ∈ R, d ≠ 0#u64) (hEv : ∀ d ∈ R, d.val % 2 = 0)
    {sc r : U64} (hsc : sc ∈ C) {rest : List U64} (hL : Lst sc = r :: rest)
    (hmP : ∀ d ∈ R, d ≠ r → mem' (rPrevA d) = mem (rPrevA d))
    (hmN : ∀ d ∈ R, d ≠ r → d ≠ rest.headD 0#u64 → mem' (rNextA d) = mem (rNextA d))
    (hmH : rest.headD 0#u64 ≠ 0#u64 → mem' (rNextA (rest.headD 0#u64)) = 0#u64)
    (hmPr : mem' (rPrevA r) = 0#u64) (hmNr : mem' (rNextA r) = 0#u64)
    {y : SchedContext} {n : Nat} (hk : σ.kheap (scRef sc) = some (.schedContext y n))
    (hk' : σ'.kheap (scRef sc) = some (.schedContext { y with scReplies := [] } n))
    (hkq : ∀ q ∈ C, q ≠ sc → σ'.kheap (scRef q) = σ.kheap (scRef q))
    {xr : Reply} (hkr : σ.kheap (specPtr r) = some (.reply xr))
    (hkr' : σ'.kheap (specPtr r) = some (.reply { xr with replySc := none }))
    (hRep : ∀ d ∈ R, ∃ xd, σ.kheap (specPtr d) = some (.reply xd))
    (hkd : ∀ d ∈ R, d ≠ r → σ'.kheap (specPtr d) = σ.kheap (specPtr d)) :
    ReplyStackRelA mem' R C σ' scRef (Function.update Lst sc []) ∧
      ReplyIsolatedA mem' C (Function.update Lst sc []) r := by
  set Lst' := Function.update Lst sc [] with hLst'
  have hL'sc : Lst' sc = [] := by simp [Lst']
  have hL'q : ∀ q, q ≠ sc → Lst' q = Lst q := fun q hq => by simp [Lst', hq]
  obtain ⟨⟨y0, n0, hk0, hy0⟩, hLR, hLnd, hLw⟩ := h.stackRel sc hsc
  have hnd' := hLnd
  rw [hL] at hnd'
  have hrrest : r ∉ rest := (List.nodup_cons.1 hnd').1
  have hmemsc : ∀ d q, q ∈ C → d ∈ Lst q → d ∈ Lst sc → q = sc := fun d q hq h1 h2 =>
    h.unique q hq sc hsc d h1 h2
  have hsub : ∀ q ∈ C, ∀ d ∈ Lst' q, q ≠ sc ∧ d ∈ Lst q := by
    intro q hq d hd
    by_cases e : q = sc
    · subst e; rw [hL'sc] at hd; cases hd
    · rw [hL'q q e] at hd; exact ⟨e, hd⟩
  have hlen : (Lst sc).length = rest.length + 1 := by rw [hL]; rfl
  have hget : ∀ i (hi : i < (Lst sc).length) j, i = j + 1 → ∀ (hj : j < rest.length), (Lst sc)[i] = rest[j] := by
    intro i hi j e hj
    subst e
    simp [hL]
  have hget0 : ∀ (h0 : 0 < (Lst sc).length), (Lst sc)[0] = r := by intro h0; simp [hL]
  -- the words of the older replies after the drop
  have hrest : ∀ j (hj : j < rest.length),
      rest[j] ∈ R ∧ rest[j] ≠ r ∧ mem' (rPrevA rest[j]) = rest.getD (j + 1) 0#u64 ∧
      mem' (rNextA rest[j]) = (0#u64 :: rest).getD j 0#u64 := by
    intro j hj
    have hmR : rest[j] ∈ R := hLR _ (by rw [hL]; exact List.mem_cons_of_mem _ (List.getElem_mem hj))
    have hne : rest[j] ≠ r := fun e => hrrest (e ▸ List.getElem_mem hj)
    have hi : j + 1 < (Lst sc).length := by omega
    obtain ⟨g1, g2₀⟩ := hLw (j + 1) hi
    have g2 : mem (rNextA (Lst sc)[j + 1]) = (Lst sc).getD j 0#u64 := g2₀
    rw [hget (j + 1) hi j rfl hj] at g1 g2
    refine ⟨hmR, hne, ?_, ?_⟩
    · rw [hmP _ hmR hne, g1, hL]
      simp
    · cases j with
      | zero =>
        have e : rest.headD 0#u64 = rest[0] := by
          cases rest with
          | nil => simp at hj
          | cons a l => rfl
        have := hmH (by rw [e]; exact hR0 _ hmR)
        rwa [e] at this
      | succ i =>
        have hne0 : rest[i + 1] ≠ rest.headD 0#u64 := by
          have e : rest.headD 0#u64 = rest[0]'(by omega) := by
            cases rest with
            | nil => simp at hj
            | cons a l => rfl
          rw [e]
          intro e'
          have := (List.nodup_iff_injective_get.1 (List.nodup_cons.1 hnd').2) (a₁ := ⟨i + 1, hj⟩)
            (a₂ := ⟨0, by omega⟩) (by simpa using e')
          simp at this
        rw [hmN _ hmR hne hne0, g2, hL]
        simp
  have hdet' : ∀ d, d ∈ Lst sc → ∀ q ∈ C, d ∉ Lst' q := by
    intro d hd q hq h'
    obtain ⟨e, h2⟩ := hsub q hq d h'
    exact e (hmemsc d q hq h2 hd)
  have hdetold : ∀ d, (∀ q ∈ C, d ∉ Lst q) → ∀ q ∈ C, d ∉ Lst' q :=
    fun d hd q hq h' => hd q hq (hsub q hq d h').2
  refine ⟨⟨fun q hq => ?_, fun q hq q' hq' d h1 h2 => ?_, fun d hd x' hx' p => ?_, fun d hd hdd => ?_⟩, ?_⟩
  · by_cases e : q = sc
    · subst e
      refine ⟨⟨_, n, hk', by rw [hL'sc]; rfl⟩, by rw [hL'sc]; simp, by rw [hL'sc]; exact List.nodup_nil, ?_⟩
      rw [hL'sc]
      intro i hi
      cases hi
    · rw [hL'q q e]
      obtain ⟨⟨yq, nq, hkq0, hyq⟩, hqR, hqnd, hqw⟩ := h.stackRel q hq
      refine ⟨⟨yq, nq, by rw [hkq q hq e]; exact hkq0, hyq⟩, hqR, hqnd, fun i hi => ?_⟩
      have hm := List.getElem_mem hi
      have hnL : (Lst q)[i] ∉ Lst sc := fun h' => e (hmemsc _ q hq hm h')
      have hne : (Lst q)[i] ≠ r := fun e' => hnL (by rw [e', hL]; simp)
      have hne0 : (Lst q)[i] ≠ rest.headD 0#u64 := by
        intro e'
        cases hrc : rest with
        | nil =>
          rw [hrc] at e'
          exact hR0 _ (hqR _ hm) e'
        | cons a l =>
          rw [hrc] at e'
          exact hnL (by rw [e', hL, hrc]; simp)
      rw [hmP _ (hqR _ hm) hne, hmN _ (hqR _ hm) hne hne0]
      exact hqw i hi
  · obtain ⟨-, g1⟩ := hsub q hq d h1
    obtain ⟨-, g2⟩ := hsub q' hq' d h2
    exact h.unique q hq q' hq' d g1 g2
  · obtain ⟨x, hkx⟩ := hRep d hd
    have hxs := h.owner d hd x hkx
    by_cases e : d = r
    · subst e
      rw [hkr'] at hx'
      cases hx'
      refine ⟨fun hp => (by cases hp), fun ⟨q, hq, _, hhd⟩ => ?_⟩
      exact absurd (List.mem_of_mem_head? hhd) (hdet' d (by rw [hL]; simp) q hq)
    · rw [hkd d hd e, hkx] at hx'
      cases hx'
      rw [hxs p]
      constructor
      · rintro ⟨q, hq, hqp, hhd⟩
        by_cases e' : q = sc
        · subst e'
          rw [hL] at hhd
          exact absurd (Option.some.inj hhd).symm e
        · exact ⟨q, hq, hqp, by rw [hL'q q e']; exact hhd⟩
      · rintro ⟨q, hq, hqp, hhd⟩
        by_cases e' : q = sc
        · subst e'; rw [hL'sc] at hhd; cases hhd
        · exact ⟨q, hq, hqp, by rw [hL'q q e'] at hhd; exact hhd⟩
  · by_cases e : d = r
    · subst e
      rw [hmNr, hmPr]
      exact ⟨rfl, fun h' => absurd rfl h', fun h' => absurd rfl h'⟩
    by_cases hm : d ∈ rest
    · obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
      subst he
      obtain ⟨-, -, gp, gn⟩ := hrest j hj
      have inL : ∀ i (hi : i < rest.length), rest[i] ∈ Lst sc := fun i hi => by
        rw [hL]; exact List.mem_cons_of_mem _ (List.getElem_mem hi)
      refine ⟨?_, fun hne => ?_, fun hne => ?_⟩
      · rw [gn]
        cases j with
        | zero => exact headBitEvenA (r := 0#u64) (by simp)
        | succ i =>
          show headBit (rest.getD i 0#u64) = false
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact headBitEvenA (hEv _ (hrest i (by omega)).1)
      · cases j with
        | zero => rw [gn] at hne; exact absurd rfl hne
        | succ i =>
          have hi : i < rest.length := by omega
          have e1 : mem' (rNextA rest[i + 1]) = rest[i] := by
            rw [gn]; exact List.getD_eq_getElem _ _ hi
          rw [e1]
          refine ⟨(hrest i hi).1, hdet' _ (inL i hi), ?_⟩
          rw [(hrest i hi).2.2.1]
          exact List.getD_eq_getElem _ _ hj
      · by_cases hj1 : j + 1 < rest.length
        · have e1 : mem' (rPrevA rest[j]) = rest[j + 1] := by
            rw [gp]; exact List.getD_eq_getElem _ _ hj1
          rw [e1]
          refine ⟨(hrest (j + 1) hj1).1, hdet' _ (inL (j + 1) hj1), ?_⟩
          rw [(hrest (j + 1) hj1).2.2.2]
          exact List.getD_eq_getElem _ _ hj
        · rw [gp, List.getD_eq_default _ _ (by omega)] at hne
          exact absurd rfl hne
    · -- an old detached reply
      have hnL : d ∉ Lst sc := by
        rw [hL]
        intro h'
        rcases List.mem_cons.1 h' with rfl | h'
        · exact e rfl
        · exact hm h'
      have hdo : ∀ q ∈ C, d ∉ Lst q := by
        intro q hq hdq
        by_cases e' : q = sc
        · subst e'; exact hnL hdq
        · exact hdd q hq (by rw [hL'q q e']; exact hdq)
      -- a detached reply is not a live one
      have notL : ∀ z, (∀ q ∈ C, z ∉ Lst q) → z ≠ r ∧ z ∉ rest := fun z hz =>
        ⟨fun e' => hz sc hsc (by rw [e', hL]; simp), fun h' => hz sc hsc (by rw [hL]; exact List.mem_cons_of_mem _ h')⟩
      have notHead : ∀ z ∈ R, z ∉ rest → z ≠ rest.headD 0#u64 := by
        intro z hz hn e'
        cases hrc : rest with
        | nil => rw [hrc] at e'; exact hR0 z hz e'
        | cons a l => rw [hrc] at e' hn; exact hn (by rw [e']; simp)
      obtain ⟨t1, t2, t3⟩ := h.detached d hd hdo
      rw [hmP d hd e, hmN d hd e (notHead d hd hm)]
      refine ⟨t1, fun hne => ?_, fun hne => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := t2 hne
        exact ⟨g1, hdetold _ g2, by rw [hmP _ g1 (notL _ g2).1]; exact g3⟩
      · obtain ⟨g1, g2, g3⟩ := t3 hne
        exact ⟨g1, hdetold _ g2, by rw [hmN _ g1 (notL _ g2).1 (notHead _ g1 (notL _ g2).2)]; exact g3⟩
  · exact ⟨hdet' r (by rw [hL]; simp), hmNr, hmPr⟩

end
end Fl4ProofsA64.P3.Endp
