/- P3 (AArch64): cutting a live reply stack below its head. -/
import Fl4ProofsA64.P3.IpcScRemoveA

open Aeneas Aeneas.Std Result
namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched
noncomputable section

private theorem takeWhileSpecPtrA (l : List U64) (hnd : l.Nodup) (k : Nat) (hk : k < l.length) :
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

private theorem cutPopSpecA {σ σ1 : State Unit} {p t r h : ObjRef} {l : List ObjRef} {o : Option ObjRef}
    (hh : l.head? = some h) (hne : h ≠ r)
    (hu : replyUnlinkSc (Z := Unit) p r σ = ({((), σ1)}, False)) :
    replyPopSpecA p t r l o σ = replyUnlinkTcb t r σ1 := by
  unfold replyPopSpecA
  rw [nd_bind_oneSc hu, hh]
  simp only [Fl4Spec.NonDet.when, show the (some h) = h from rfl, hne, false_and, ↓reduceIte]
  exact nd_bind_oneSc (show Fl4Spec.NonDet.pure () σ1 = ({((), σ1)}, False) from rfl) _

section Store
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

private theorem cutReadNextA {s : S} {l : List U64} {sc : U64}
    (hW : ReplyStackWordsA (L.mem s) sc l) (hR : ∀ d ∈ l, d ∈ R) (PE : EPlaced Z.T E R Bf)
    {k : Nat} (hk : k + 1 < l.length) :
    obj.Reply.next st l[k + 1] s = ok l[k] ∧ headBit (L.mem s (rNextA l[k + 1])) = false := by
  have hraw : L.mem s (rNextA l[k + 1]) = l.getD k 0#u64 := (hW (k + 1) hk).2
  rw [List.getD_eq_getElem _ _ (by omega)] at hraw
  have he := replyPointerEvenA (Z := Z) PE (hR _ (List.getElem_mem (by omega : k < l.length)))
  exact ⟨(eq_of_spec_fd (obj.Reply.next.spec s _)).trans (by rw [hraw, mask1_of_even he]),
    by rw [hraw]; exact headBitEvenA he⟩

private theorem cutReadPrevA {s : S} {l : List U64} {sc : U64}
    (hW : ReplyStackWordsA (L.mem s) sc l) (hR : ∀ d ∈ l, d ∈ R) (PE : EPlaced Z.T E R Bf)
    {k : Nat} (hk : k < l.length) :
    obj.Reply.prev st l[k] s = ok (l.getD (k + 1) 0#u64) ∧
      (l.getD (k + 1) 0#u64 ≠ 0#u64 → l.getD (k + 1) 0#u64 ∈ R) := by
  have hraw := (hW k hk).1
  have hpa : l.getD (k + 1) 0#u64 ≠ 0#u64 → l.getD (k + 1) 0#u64 ∈ R := by
    intro h
    by_cases hlt : k + 1 < l.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hR _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)] at h
      exact (h rfl).elim
  refine ⟨(eq_of_spec_fd (obj.Reply.prev.spec s _)).trans ?_, hpa⟩
  rw [hraw]
  by_cases h : l.getD (k + 1) 0#u64 = 0#u64
  · rw [h, zero_or_masked]
  · rw [mask1_of_even (replyPointerEvenA (Z := Z) PE (hpa h))]

/-- Cut off the removed reply and the older callers, then unlink the removed reply's TCB. -/
theorem replyRemoveCutRefA {s : S} {σ : State Unit} (a : A) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {sc r t : U64} (hc : sc ∈ Z.C) (ht : t ∈ Z.T)
    {k : Nat} (hk : k + 1 < (stack sc).length) (hr : (stack sc)[k + 1] = r)
    (cov : ScReplyCovA Z.C m σ (specPtr r))
    {xt : Tcb} {xr : Reply} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hkr : σ.kheap (specPtr r) = some (.reply xr)) (hb : xr.replyTcb = some (specPtr t))
    (hst : xt.tcbState = .blockedOnReply (specPtr r) ∨
      ∃ ep d, xt.tcbState = .blockedOnReceive ep (some (specPtr r)) d)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue) :
    ipc.reply_remove st ar s a r t ⦃ out => out.2 = a ∧ ∃ σ',
      replyRemove (Z := Unit) (specPtr t) (specPtr r) σ = ({((), σ')}, False) ∧
      IpcSchedRelA st Z m κ out.1 σ' ∧ EpStateRel Z.T E R Bf (L.mem out.1) σ' ∧
      ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) (Function.update stack sc ((stack sc).take (k + 1))) ∧
      ReplyIsolatedA (L.mem out.1) Z.C (Function.update stack sc ((stack sc).take (k + 1))) r ⦄ := by
  subst r
  obtain ⟨Q, RR, H⟩ := H
  obtain ⟨⟨x, n, hx, hL⟩, hR, hnd, hW⟩ := HS.stackRel sc hc
  have hrM : (stack sc)[k + 1] ∈ stack sc := List.getElem_mem hk
  have hrR := hR _ hrM
  have hprevR : (stack sc)[k] ∈ R := hR _ (List.getElem_mem (by omega : k < (stack sc).length))
  have h0 : 0 < (stack sc).length := by omega
  have hHead : (stack sc).head? = some (stack sc)[0] := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  have hne : (stack sc)[0] ≠ (stack sc)[k + 1] := by
    intro e
    have j := (List.nodup_iff_injective_get.1 hnd) (a₁ := ⟨0, h0⟩) (a₂ := ⟨k + 1, hk⟩)
      (by simpa using e)
    exact Nat.ne_of_lt (Nat.zero_lt_succ k) (congrArg Fin.val j)
  have hrs : xr.replySc = none := by
    cases ho : xr.replySc with
    | none => rfl
    | some p =>
      obtain ⟨c, hc', _, hh⟩ := (HS.owner _ hrR xr hkr p).1 ho
      have e := HS.unique c hc' sc hc _ (List.mem_of_mem_head? hh) hrM
      subst c
      exact (hne (Option.some.inj (hHead.symm.trans hh))).elim
  have hh : x.scReplies.head? = some (specPtr (stack sc)[0]) := by rw [hL, List.head?_map, hHead]; rfl
  have hnePtr : specPtr (stack sc)[0] ≠ specPtr (stack sc)[k + 1] := fun e => hne (specPtr_inj e)
  obtain ⟨hU, HS1, F⟩ := reply_remove_cutA H hc hkr hrs hx hh hnePtr
  let σ1 := repStA σ (scNameA m sc) x n (x.scReplies.takeWhile fun r => decide (r ≠ specPtr (stack sc)[k + 1]))
  have hEq : (x.scReplies.takeWhile fun r => decide (r ≠ specPtr (stack sc)[k + 1])) =
      ((stack sc).take (k + 1)).map specPtr := by rw [hL]; exact takeWhileSpecPtrA _ hnd _ hk
  have hx1 : σ1.kheap (scNameA m sc) = some (.schedContext { x with scReplies := ((stack sc).take (k + 1)).map specPtr } n) := by
    unfold σ1 repStA
    rw [hEq, updKSc_same]
  have hof q (he : q ≠ scNameA m sc) : σ1.kheap q = σ.kheap q := repStA_ne he
  have kt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by
    rw [hof _ (by intro e; rw [e, hx] at hkt; cases hkt)]
    exact hkt
  have kr1 : σ1.kheap (specPtr (stack sc)[k + 1]) = some (.reply xr) := by
    rw [hof _ (by intro e; rw [e, hx] at hkr; cases hkr)]
    exact hkr
  have hq1 : ∀ e ∈ E, ∀ z, σ1.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
    intro e he z hz
    obtain ⟨z0, hz0, _⟩ := HE.ep e he
    rw [hof _ (by intro e'; rw [e', hx] at hz0; cases hz0), hz0] at hz
    cases hz
    exact hq e he _ hz0
  have E1 := HE.frame PE (fun _ _ _ => rfl) (epFrameOfMcsA H.toSchedSRN P F rfl).2
  obtain ⟨en, eb⟩ := cutReadNextA (Z := Z) hW hR PE hk
  obtain ⟨ep, hp⟩ := cutReadPrevA (Z := Z) hW hR PE hk
  rw [replyRemoveSpliceProgramA (ar := ar) s a _ t _ _ en ep eb]
  refine WP.spec_bind (replySplicePrepareRefA HS1 P PE E1 hrR (fun _ => hprevR) hp) ?_
  rintro s1 ⟨H1, E2, mP, mN, mPn, mNp, mPr, mNr⟩
  have ev d (hd : d ∈ R) := replyPointerEvenA (Z := Z) PE hd
  have hn d (hd : d ∈ R) (hd1 : d ≠ (stack sc)[k + 1])
      (hd2 : ∀ h : k + 1 + 1 < (stack sc).length, d ≠ (stack sc)[k + 1 + 1]) :=
    mN d hd hd1 (by
      by_cases h : k + 1 + 1 < (stack sc).length
      · rw [List.getD_eq_getElem _ _ h]; exact hd2 h
      · rw [List.getD_eq_default _ _ (by omega)]; exact replyPointerNonzeroA (Z := Z) PE hd)
  have hp1 (h : k + 1 + 1 < (stack sc).length) :
      L.mem s1 (rNextA (stack sc)[k + 1 + 1]) = 0#u64 := by
    have e := List.getD_eq_getElem (stack sc) (0#u64) h
    have hnz := replyPointerNonzeroA (Z := Z) PE (hR _ (List.getElem_mem h))
    exact e ▸ mNp (fun z => hnz (e.symm.trans z))
  obtain ⟨SR1, i1⟩ := HS.cut ev hc (k := k + 1) (by omega) hk mP hn
    (mPn (replyPointerNonzeroA (Z := Z) PE hprevR)) hp1 mPr mNr hx hx1
    (fun c hc' hne e => hne (H.scp.inj c hc' sc hc e))
    (fun d hd => let ⟨y, hy, _⟩ := HE.reply d hd; ⟨y, hy⟩) hof
  refine WP.spec_bind (unlinkReplyRelA H1 P PE E2 SR1 ht hrR i1 kt1 kr1 hb hst hq1) ?_
  rintro s2 ⟨σ2, hF, H2, E3, SR2, i2⟩
  rw [WP.spec_ok, replyRemoveSomeA hkr hb (HS.scWithReply_some hc hrM cov) hx hkt, cutPopSpecA hh hnePtr hU]
  exact ⟨rfl, σ2, hF, ⟨Q, RR, H2⟩, E3, SR2, i2⟩

end Store
end
end Fl4ProofsA64.P3.Endp
