/-
P3 (AArch64): the successful SchedContext Unbind execution arm when the
SC is bound to neither a TCB nor a notification at the caller restart.
Ports x86 `ScDecodeSc.unbind_invoke_refines`, with the ratified reply effect outside
the ordinary scheduler frame. The SC may still have a reply stack.
-/
import Fl4ProofsA64.P3.ScUnbEmptyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

theorem obj.Sc.ntfn.valA (s : S) (sc : U64) :
    obj.Sc.ntfn st sc s ⦃ v => v = L.mem s (scWA sc 40#u64) ⦄ := by
  unfold obj.Sc.ntfn
  step*
  simp_all [scWA, layout.sc.NTFN]

theorem unbind_ntfn_noneA (s : S) (sc : U64) (h0 : L.mem s (scWA sc 40#u64) = 0#u64) :
    schedcontext.unbind_ntfn st s sc ⦃ r => r = s ⦄ := by
  unfold schedcontext.unbind_ntfn
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro b rfl
  split
  · exact (WP.spec_ok _).2 rfl
  · refine WP.spec_bind (obj.Sc.ntfn.valA s sc) ?_
    rintro i rfl
    rw [h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

theorem schedContextUnbindNtfn_noneA {σ : Fl4SpecA64.State Unit} {sc : Fl4SpecA64.ObjRef}
    {x : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap sc = some (.schedContext x n)) (h0 : x.scNtfn = none) :
    Fl4SpecA64.schedContextUnbindNtfn (Z := Unit) sc σ = ({((), σ)}, False) := by
  have h : Fl4SpecA64.getScObjRef (Z := Unit) Fl4SpecA64.SchedContext.scNtfn sc σ = ({(none, σ)}, False) := by
    unfold Fl4SpecA64.getScObjRef
    rw [nd_bind_oneSc (getSchedContext_eqA hk), h0]
    rfl
  unfold Fl4SpecA64.schedContextUnbindNtfn
  rw [nd_bind_oneSc h]
  rfl

/-- The literal post-restart Unbind program, including its SC reply stack. -/
theorem sc_unbind_invoke_empty_targetsA {A : Type} {ar : machine.Arch A}
    {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C) (h0 : sc ≠ 0#u64)
    (ht : L.mem s (scTcbA sc) = 0#u64) (hn : L.mem s (scWA sc 40#u64) = 0#u64)
    (hkr : ∀ x n, σ.kheap (scNameA m sc) = some (.schedContext x n) → ∀ R, x.scReplies.head? = some R →
      ∃ xr, σ.kheap R = some (.reply xr))
    (hrw : L.mem s (scReplyA sc) ≠ 0#u64 → Aligned (rNextA (L.mem s (scReplyA sc))) ∧
      ¬ SReadA st Z m s σ (rNextA (L.mem s (scReplyA sc)))) :
    (do
      let (s1, a1) ← schedcontext.unbind_all_tcbs st ar s a sc
      let s2 ← schedcontext.unbind_ntfn st s1 sc
      let s3 ← schedcontext.unbind_reply st s2 sc
      ok (s3, a1)) ⦃ r => r.2 = a ∧ ∃ σ',
        Fl4SpecA64.invokeSchedContext (Z := Unit) (.invokeSchedContextUnbind (scNameA m sc)) σ = ({([], σ')}, False) ∧
        SchedSRA st Z m κ r.1 σ' ∧
        WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨
          (L.mem s (scReplyA sc) ≠ 0#u64 ∧ b = rNextA (L.mem s (scReplyA sc)))) ∧
        SSzA σ σ' ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  have hN : x.scNtfn = none := by rw [hx.ntfn, hn, optRefS_zero]
  refine WP.spec_bind (sc_unbind_all_tcbs_emptyA (ar := ar) H a hc ht) ?_
  rintro r ⟨he, hU, -, -⟩
  subst r
  change (do
    let s2 ← schedcontext.unbind_ntfn st s sc
    let s3 ← schedcontext.unbind_reply st s2 sc
    ok (s3, a)) ⦃ _ => _ ⦄
  refine WP.spec_bind (unbind_ntfn_noneA s sc hn) ?_
  intro s2 he2
  subst s2
  refine WP.spec_bind (sc_unbind_replyA H hc h0 hkr hrw) ?_
  rintro s3 ⟨x', n', hk', hR, H', hw, hz⟩
  rw [WP.spec_ok]
  refine ⟨rfl, _, ?_, H', hw, hz⟩
  change (do
    Fl4SpecA64.schedContextUnbindAllTcbs (Z := Unit) (scNameA m sc)
    Fl4SpecA64.schedContextUnbindNtfn (scNameA m sc)
    Fl4SpecA64.schedContextUnbindReply (scNameA m sc)
    pure ([] : List Fl4SpecA64.Data)) σ = _
  rw [nd_bind_oneSc hU, nd_bind_oneSc (schedContextUnbindNtfn_noneA hk hN), nd_bind_oneSc hR]
  rfl

end

end Fl4ProofsA64.P3.Sched
