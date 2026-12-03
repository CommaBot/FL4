/-
P3 (AArch64): Unbind execution, including a bound local TCB and a live
notification (x86 ScDecodeSc.unbind_invoke_refines). The notification
and head-reply words are explicit in the final frame.
-/
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.ScUnbAllA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

theorem scOpt_injA {a b : U64} (h : optRefS a = optRefS b) : a = b := by
  by_cases ha : a = 0#u64 <;> by_cases hb : b = 0#u64
  · rw [ha, hb]
  · rw [ha, optRefS_zero, optRefS_ne hb] at h
    cases h
  · rw [hb, optRefS_zero, optRefS_ne ha] at h
    cases h
  · rw [optRefS_ne ha, optRefS_ne hb] at h
    exact specPtr_inj (Option.some.inj h)

private theorem scUnbindAll_scA {σ σ' : State Unit} {p : ObjRef} {xs : SchedContext} {ns : Nat}
    (hks : σ.kheap p = some (.schedContext xs ns)) (hni : p ≠ idleScPtr)
    (hne : xs.scTcb ≠ some σ.curThread)
    (ht : ∀ t, xs.scTcb = some t → ∃ xt, σ.kheap t = some (.tcb xt) ∧ xt.tcbDomain = 0)
    (he : schedContextUnbindAllTcbs (Z := Unit) p σ = ({((), σ')}, False)) :
    σ'.kheap p = some (.schedContext { xs with scTcb := none } ns) := by
  cases h : xs.scTcb with
  | none =>
    rw [schedContextUnbindAllTcbs_noneA hks h] at he
    have e := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst he))
    change σ = σ' at e
    rw [← e]
    have hx : { xs with scTcb := none } = xs := by cases xs; simp_all
    rwa [hx]
  | some t =>
    obtain ⟨xt, hk, hd⟩ := ht t h
    have hct : t ≠ σ.curThread := fun e => hne (by rw [h, e])
    let σq := setRqA σ xt.tcbPriority (tcbSchedDequeue t (σ.readyQueues 0 xt.tcbPriority))
    have hrs : Fl4Spec.NonDet.when (t = σ.curThread) (rescheduleRequired (Z := Unit)) σ =
        ({((), σ)}, False) := by
      unfold Fl4Spec.NonDet.when
      rw [if_neg hct]
      rfl
    have hdq := tcbSchedAction_eqA hk hd tcbSchedDequeue
    have hU := schedContextUnbindTcb_eqA hks h (σ2 := σq) hks hk hrs hdq
    unfold schedContextUnbindAllTcbs at he
    rw [nd_bind_oneSc (getSchedContext_eqA hks), h, Fl4Spec.NonDet.when, if_pos ⟨by simp, hni⟩, hU] at he
    have e := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst he))
    have hp : p ≠ t := by intro e; rw [e, hk] at hks; cases hks
    change unbStA (releaseRemoveStA σq t) p t xs ns xt = σ' at e
    rw [← e, unbStA_kheap hp, if_neg hp, if_pos rfl]

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem scRead_back_szA {Z : XSetsA} {m : McState} {s s' : S} {σ σ' : State Unit}
    (hkb : L.ksb s' = L.ksb s) (hsz : SSzA σ σ') {b : U64} :
    SReadA st Z m s' σ' b → SReadA st Z m s σ b := by
  intro h
  rcases h with ⟨c, hc, o, hk, he⟩ | h | h | h | ⟨sc, hc, y, k, hy, hb⟩
  · exact Or.inl ⟨c, hc, o, hk, he.trans (nodeAt_of_ksb hkb c o)⟩
  · exact Or.inr (Or.inl (by rwa [hkb] at h))
  · exact Or.inr (Or.inr (Or.inl (by rwa [hkb] at h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨x, hx⟩ := hsz _ y k hy
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sc, hc, x, k, hx, hb⟩)))

private theorem linkClear_frameA {σ σ' : State Unit} {p : ObjRef} {xs : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext xs k))
    (hf : ∀ n, xs.scNtfn = some n → ∃ x, σ.kheap n = some (.notification x))
    (h : schedContextUnbindNtfn (Z := Unit) p σ = ({((), σ')}, False)) :
    (∃ y, σ'.kheap p = some (.schedContext y k) ∧ y.scReplies = xs.scReplies) ∧
      (∀ r x, σ.kheap r = some (.reply x) → σ'.kheap r = some (.reply x)) ∧ SSzA σ σ' := by
  cases hn : xs.scNtfn with
  | none =>
    rw [schedContextUnbindNtfn_noneA hk hn] at h
    have e := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))
    change σ = σ' at e
    subst σ'
    exact ⟨⟨xs, hk, rfl⟩, fun _ _ hr => hr, SSzA.refl σ⟩
  | some q =>
    obtain ⟨xn, hkn⟩ := hf q hn
    rw [schedContextUnbindNtfn_someA hk hkn hn] at h
    have e := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))
    change scNtfnLinkStA σ p q xs k xn false = σ' at e
    subst σ'
    have hpq : p ≠ q := by intro e; rw [e, hkn] at hk; cases hk
    let σn := updKSc σ q (.notification { xn with ntfnSc := none })
    have hks : σn.kheap p = some (.schedContext xs k) := by simp [σn, updKSc, hpq, hk]
    have hh : (scNtfnLinkStA σ p q xs k xn false).kheap =
        Function.update σn.kheap p (some (.schedContext { xs with scNtfn := none } k)) := by
      unfold scNtfnLinkStA
      rw [updKSc_kheap]
      rfl
    refine ⟨⟨{ xs with scNtfn := none }, by rw [hh, Function.update_self], rfl⟩, ?_, ?_⟩
    · intro r x hr
      have hrp : r ≠ p := by intro e; rw [e, hk] at hr; cases hr
      have hrq : r ≠ q := by intro e; rw [e, hkn] at hr; cases hr
      simpa [scNtfnLinkStA, updKSc, hrp, hrq] using hr
    · refine SSzA.trans (σ2 := σn) ?_ (SSzA.of_upd hks hh)
      intro r y n hr
      by_cases he : r = q
      · subst r
        simp [σn, updKSc] at hr
      · exact ⟨y, by simpa [σn, updKSc, he] using hr⟩

/-- The Unbind execution sequence after Restart. The original decode's
self-unbind rejection gives `hne`. The bound TCB uses gen 15's local
no-op-stall scope. -/
theorem sc_unbind_invokeA {A : Type} {ar : machine.Arch A}
    {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64) (hni : scNameA m sc ≠ idleScPtr)
    (hne : L.mem s (scTcbA sc) ≠ L.curW s)
    (ht : ∀ t, L.mem s (scTcbA sc) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s (scA t) = sc ∧ L.mem s (affA t) = L.cpu s ∧
        L.mem s (core.num.U64.wrapping_add t 3664#u64) = 0#u64)
    (hn : let n := L.mem s (scWA sc 40#u64); n ≠ 0#u64 →
      (∃ x, σ.kheap (specPtr n) = some (.notification x)) ∧
      Aligned (nScSc n) ∧ ¬ SReadA st Z m s σ (nScSc n))
    (hkr : ∀ x k, σ.kheap (scNameA m sc) = some (.schedContext x k) → ∀ r,
      x.scReplies.head? = some r → ∃ xr, σ.kheap r = some (.reply xr))
    (hrw : L.mem s (scReplyA sc) ≠ 0#u64 → Aligned (rNextA (L.mem s (scReplyA sc))) ∧
      ¬ SReadA st Z m s σ (rNextA (L.mem s (scReplyA sc)))) :
    (do
      let (s1, a1) ← schedcontext.unbind_all_tcbs st ar s a sc
      let s2 ← schedcontext.unbind_ntfn st s1 sc
      let s3 ← schedcontext.unbind_reply st s2 sc
      ok (s3, a1)) ⦃ r => r.2 = a ∧ ∃ σ' Q' R',
        invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (scNameA m sc)) σ = ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ r.1 σ' ∧
        WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨
          (L.mem s (scWA sc 40#u64) ≠ 0#u64 ∧ b = nScSc (L.mem s (scWA sc 40#u64))) ∨
          (L.mem s (scReplyA sc) ≠ 0#u64 ∧ b = rNextA (L.mem s (scReplyA sc)))) ∧ SSzA σ σ' ⦄ := by
  obtain ⟨xs, k, hks, hxs⟩ := H.scr.sc sc hc
  let t := L.mem s (scTcbA sc)
  let n := L.mem s (scWA sc 40#u64)
  let rp := L.mem s (scReplyA sc)
  have htc : xs.scTcb = optRefS t := by rw [hxs.tcb, ← scTcbA_eqSc]
  have hh : xs.scTcb ≠ some σ.curThread := by
    rw [htc, H.sch.curThread]
    by_cases e : t = 0#u64
    · rw [e, optRefS_zero]
      simp
    · rw [optRefS_ne e]
      exact fun h => hne (specPtr_inj (Option.some.inj h))
  have htd : ∀ T, xs.scTcb = some T → ∃ xt, σ.kheap T = some (.tcb xt) ∧ xt.tcbDomain = 0 := by
    intro T hT
    have t0 : t ≠ 0#u64 := by
      intro e
      rw [htc, e, optRefS_zero] at hT
      cases hT
    rw [htc, optRefS_ne t0] at hT
    obtain ⟨xt, hk, hd, -, -⟩ := H.rest.prio t (ht t rfl t0).1
    exact ⟨xt, Option.some.inj hT ▸ hk, hd⟩
  refine WP.spec_bind (sc_unbind_all_tcbs_localA H hst a hc h0 hni ht) ?_
  rintro ⟨s1, a1⟩ ⟨rfl, σ1, Q1, R1, hu, H1, F1⟩
  let Z1 := { Z with Q := Q1, R := R1 }
  have hks1 := scUnbindAll_scA hks hni hh htd hu
  obtain ⟨x1, k1, hx1K, hx1⟩ := H1.scr.sc sc hc
  rw [hks1] at hx1K
  cases hx1K
  have n1 : L.mem s1 (scWA sc 40#u64) = n := scOpt_injA (hx1.ntfn.symm.trans hxs.ntfn)
  have hp1 : ∀ p x, σ.kheap p = some (.reply x) → σ1.kheap p = some (.reply x) :=
    fun p x hk => F1.keep.obj p _ hk (fun _ _ e => by cases e) (fun _ e => by cases e)
  have hn1 : ∀ p, ({ xs with scTcb := none }).scNtfn = some p → ∃ x, σ1.kheap p = some (.notification x) := by
    intro p hp
    change ({ xs with scTcb := none }).scNtfn = some p at hp
    have e : optRefS n = some p := hxs.ntfn.symm.trans hp
    have n0 : n ≠ 0#u64 := by intro e0; rw [e0, optRefS_zero] at e; cases e
    rw [optRefS_ne n0] at e
    obtain ⟨x, hk⟩ := (hn n0).1
    exact ⟨x, Option.some.inj e ▸ F1.keep.obj _ _ hk (fun _ _ e => by cases e) (fun _ e => by cases e)⟩
  have wpNtfn : schedcontext.unbind_ntfn st s1 sc ⦃ s2 => ∃ σ2,
      schedContextUnbindNtfn (Z := Unit) (scNameA m sc) σ1 = ({((), σ2)}, False) ∧
      SchedSRA st Z1 m κ s2 σ2 ∧
      WritesIn st s1 s2 (fun b => MWrA (st := st) Z1 m σ1 s1 b ∨ (n ≠ 0#u64 ∧ b = nScSc n)) ⦄ := by
    by_cases hn0 : n = 0#u64
    · rw [hn0] at n1
      refine WP.spec_mono (unbind_ntfn_noneA s1 sc n1) ?_
      rintro _ rfl
      exact ⟨σ1, schedContextUnbindNtfn_noneA hks1 (by rw [hx1.ntfn, n1, optRefS_zero]), H1, WritesIn.refl _ _⟩
    · obtain ⟨⟨x, hk⟩, hal, hout⟩ := hn hn0
      have hkn := F1.keep.obj _ _ hk (fun _ _ e => by cases e) (fun _ e => by cases e)
      have hf := sc_unbind_ntfn_someA H1 hc h0 hn0 hal
        (fun hh => hout (scRead_back_szA F1.wr.1 F1.sz hh)) n1 hkn
      refine WP.spec_mono hf ?_
      rintro _ ⟨σ2, h, H2, -, w⟩
      exact ⟨σ2, h, H2, w.mono fun _ h => h.imp id fun e => ⟨hn0, e⟩⟩
  refine WP.spec_bind wpNtfn ?_
  rintro s2 ⟨σ2, hU, H2, w2⟩
  obtain ⟨⟨x2, hks2, hr2⟩, hp2, hz2⟩ := linkClear_frameA hks1 hn1 hU
  have hS := F1.sz.trans hz2
  have w12 : WritesIn st s s2 (fun b => MWrA (st := st) Z m σ s b ∨ (n ≠ 0#u64 ∧ b = nScSc n)) :=
    (F1.wr.trans w2).mono fun _ h => h.elim Or.inl fun h => h.imp (mwr_back rfl rfl F1.sz F1.wr.1) id
  obtain ⟨x2', k2, hh2, hre⟩ := H2.scr.sc sc hc
  rw [hks2] at hh2
  cases hh2
  have ep : L.mem s2 (scReplyA sc) = rp := by
    rw [scReplyA_eqS]
    apply scOpt_injA
    rw [← hre.reply, hr2, hxs.reply, ← scReplyA_eqS]
  refine WP.spec_bind (sc_unbind_replyA H2 hc h0 ?_ ?_) ?_
  · intro x k hx r hr
    rw [hks2] at hx
    cases hx
    rw [hr2] at hr
    obtain ⟨xr, hxr⟩ := hkr xs _ hks r hr
    exact ⟨xr, hp2 _ _ (hp1 _ _ hxr)⟩
  · intro hp
    rw [ep] at hp ⊢
    exact ⟨(hrw hp).1, fun h => (hrw hp).2 (scRead_back_szA w12.1 hS h)⟩
  · rintro s' ⟨x', k', hk', hs', H', w', hz'⟩
    rw [WP.spec_ok]
    refine ⟨rfl, _, Q1, R1, ?_, H', ?_, hS.trans hz'⟩
    · change (do schedContextUnbindAllTcbs (Z := Unit) (scNameA m sc)
                 schedContextUnbindNtfn (scNameA m sc)
                 schedContextUnbindReply (scNameA m sc)
                 pure ([] : List Data)) σ = _
      rw [nd_bind_oneSc hu, nd_bind_oneSc hU, nd_bind_oneSc hs']
      rfl
    · exact (w12.trans w').mono fun b h => h.elim
        (fun h => h.imp id Or.inl)
        (fun h => h.imp (mwr_back rfl rfl hS w12.1) (fun e => Or.inr (by rwa [ep] at e)))

end

end

end Fl4ProofsA64.P3.Sched
