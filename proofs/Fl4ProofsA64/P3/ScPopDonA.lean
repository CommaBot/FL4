/-
P3 (aarch64, A64-P3-MCS gen 13): **`reply_pop`'s donation back to the caller** on `SchedSRA` / `SchedSRB` (ruling
03:02Z gen-13 items 1–2; x86 `P3/ScCallPopRef`'s `donate_unbound_refines` and `reply_pop_refines` (its donation
branch), ported).

FL4's `reply_pop` (`crates/fl4-core/src/ipc.rs:197–199`) donates the popped SC to the caller `t` when `t` has none:
`if t.sc(s) == 0 { schedcontext::donate(s, a, Sc(next), t) }`; l4v `reply_remove` does
`when (the replies.head? = r ∧ callerSc = None) (sched_context_donate sc caller)`. The SC is either bound to the
replier `f` (the usual `reply_pop` of `do_reply_transfer`) or to no thread (the replier lost it).

* **`sc_donate_unbA`** (x86 `donate_unbound_refines`): FL4 `schedcontext::donate sc t` of an SC bound to no TCB,
  local case, against l4v `sched_context_donate`: single outcome, `SchedSRB … (specPtr t)`, frame `MFrA`
  (`donate_localA` + `SchedSRA.donateB` + `donate_specA` + `SchedSRN.don_mfr`).
* **`reply_pop_donFromA`** / **`reply_pop_donUnbA`**: FL4's `if t.sc == 0 { donate }` (the extracted `reply_pop`'s
  branch after `obj.Tcb.sc`) against l4v's `when (the l.head? = R ∧ tcb_sched_context = None) (sched_context_donate)`,
  for an SC bound to `f` (`sc_donate_fromA`) and for an unbound SC; the branch without a donation keeps `SchedSRA`
  (`SchedSRA.toB`). `RelIfBoundSc` at `specPtr t` after the donation (for `SchedSRB.toA`) is the join's obligation
  (ruling 03:02Z item 2; x86 `hrel`).
* **`stall_keepA`** (item 2): FL4's `remote_tcb_stall f` stalls nothing (A64 P1 `stall_none`) at any state reached by
  writes off `f`'s `AFFINITY` and `VCPU` words from one where `f` is on the current core with no bound VCPU; so
  `sc_donate_fromA`'s `hstall` at `reply_push`'s donation follows from its start (all of `reply_push`'s lines 170–179
  write elsewhere).

No named premise. Hypotheses: those of `sc_donate_fromA` (bound case) / `SchedSRA.donateB` (unbound case: `htw0`,
`hni`, `hmig` the local case), `hkt` (the caller's spec TCB), `hhd` (the stack's head is the popped reply).
-/
import Fl4ProofsA64.P3.ScPopA
import Fl4ProofsA64.P1.LocalTimerSet
import Fl4ProofsA64.P1.FastDecline
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **`sched_context_donate` of an SC bound to no TCB** (module docstring; x86 `donate_unbound_refines`). -/
theorem sc_donate_unbA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hsc0 : sc ≠ 0#u64) (htw0 : L.mem s (scTcbA sc) = 0#u64) (hts0 : L.mem s (scA t) = 0#u64)
    (hni : NotIdleScA m (scNameA m sc)) (hmig : L.mem s (affA t) = L.mem s (scCoreA sc)) :
    schedcontext.donate st ar s a sc t ⦃ r => r.2 = a ∧ ∃ σ',
      Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t) σ = ({((), σ')}, False) ∧
      SchedSRB st Z m κ r.1 σ' (specPtr t) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xs, ns, hks, hxs⟩ := H.scr.sc sc hsc
  obtain ⟨xt, hkt, -⟩ := H.sch.tcb t ht
  have hx0 : xs.scTcb = none := by rw [hxs.tcb, ← scTcbA_eqSc, htw0, optRefS_zero]
  have hNT : scNameA m sc ≠ specPtr t := fun e => by rw [e, hkt] at hks; cases hks
  obtain ⟨hA1, hA2, -⟩ := H.donAddr hsc ht
  have H2 := H.donateB hsc ht hsc0 htw0 hts0 hni hks hkt
  have hwD : WritesIn st s (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (fun b => b = scTcbA sc ∨ b = scA t) :=
    (writesIn_wr hA1).trans (writesIn_wr hA2)
  obtain ⟨-, -, tK, -⟩ := H.donW hsc ht hwD
  have hmig2 : L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (affA t) =
      L.mem (L.wr (L.wr s (scTcbA sc) t) (scA t) sc) (scCoreA sc) := by
    rw [show affA t = wa t 3520#u64 from rfl, tK t ht 3520#u64 (by simp) (by simp) (fun _ => by simp),
      H2.scCore sc hsc, ← H.scCore sc hsc]
    exact hmig
  refine WP.spec_mono (donate_localA s a sc t htw0 hmig2) ?_
  rintro r rfl
  exact ⟨rfl, _, donate_specA hks hkt hx0, H2,
    H.toSchedSRN.don_mfr hsc ht (hwD.mono fun b hb => hb.elim Or.inl fun e => Or.inr (Or.inl e))
      (SKeepA.two (fun p => donStA_kheap hNT p) hks hkt)⟩

/-- **`reply_pop`'s donation branch, the SC bound to the replier `f`** (module docstring). -/
theorem reply_pop_donFromA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ) (a : A)
    {sc f t : U64} (hsc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hf : f ∈ Z.T) (hfs : L.mem s (scA f) = sc)
    (ht : t ∈ Z.T) (hfon : L.mem s (affA f) = L.cpu s)
    (hnqs : ∀ d p, specPtr f ∉ σ.readyQueues d p) (hnr : specPtr f ∉ σ.releaseQueue)
    (hstall : smp.remote_tcb_stall st ar s a f = ok (s, a))
    (hmig : L.mem s (affA t) = L.mem s (scCoreA sc)) (hni : NotIdleScA m (scNameA m sc))
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List Fl4SpecA64.ObjRef} {R : Fl4SpecA64.ObjRef} (hhd : l.head? = some R) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ r => r.2 = a ∧
      ∃ σ' Q', Fl4Spec.NonDet.when (Fl4SpecA64.the l.head? = R ∧ xt.tcbSchedContext = none)
          (Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
        SchedSRB st { Z with Q := Q' } m κ r.1 σ' (specPtr t) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xt0, hkt0, hsct⟩ := H.sch.tcb t ht
  rw [hkt] at hkt0; cases hkt0
  have hthe : Fl4SpecA64.the l.head? = R := by rw [hhd]; rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    have hxn : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    have hft : f ≠ t := fun e => hsc0 (by rw [← hfs, e, h0])
    refine WP.spec_mono (sc_donate_fromA H hst a hsc hsc0 hf hfs ht h0 hft hfon hnqs hnr hstall hmig hni) ?_
    rintro r ⟨h1, σ', Q', hD, H', F'⟩
    refine ⟨h1, σ', Q', ?_, H', F'⟩
    unfold Fl4Spec.NonDet.when; rw [if_pos ⟨hthe, hxn⟩]; exact hD
  · rw [if_neg h0]
    have hxn : xt.tcbSchedContext ≠ none := by rw [hsct]; simp [optScA, h0]
    refine (WP.spec_ok _).2 ⟨rfl, σ, Z.Q, ?_, H.toB _, MFrA.refl _ _ _ _⟩
    unfold Fl4Spec.NonDet.when; rw [if_neg (fun h => hxn h.2)]; rfl

/-- **`reply_pop`'s donation branch, the SC bound to no thread** (module docstring). -/
theorem reply_pop_donUnbA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc t : U64} (hsc : sc ∈ Z.C) (ht : t ∈ Z.T)
    (hsc0 : sc ≠ 0#u64) (htw0 : L.mem s (scTcbA sc) = 0#u64) (hni : NotIdleScA m (scNameA m sc))
    (hmig : L.mem s (affA t) = L.mem s (scCoreA sc))
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    {l : List Fl4SpecA64.ObjRef} {R : Fl4SpecA64.ObjRef} (hhd : l.head? = some R) :
    (if L.mem s (scA t) = 0#u64 then schedcontext.donate st ar s a sc t else ok (s, a)) ⦃ r => r.2 = a ∧
      ∃ σ', Fl4Spec.NonDet.when (Fl4SpecA64.the l.head? = R ∧ xt.tcbSchedContext = none)
          (Fl4SpecA64.schedContextDonate (Z := Unit) (scNameA m sc) (specPtr t)) σ = ({((), σ')}, False) ∧
        SchedSRB st Z m κ r.1 σ' (specPtr t) ∧ MFrA (st := st) Z m s r.1 σ σ' ⦄ := by
  obtain ⟨xt0, hkt0, hsct⟩ := H.sch.tcb t ht
  rw [hkt] at hkt0; cases hkt0
  have hthe : Fl4SpecA64.the l.head? = R := by rw [hhd]; rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · rw [if_pos h0]
    have hxn : xt.tcbSchedContext = none := by rw [hsct, h0]; simp [optScA]
    refine WP.spec_mono (sc_donate_unbA H a hsc ht hsc0 htw0 h0 hni hmig) ?_
    rintro r ⟨h1, σ', hD, H', F'⟩
    refine ⟨h1, σ', ?_, H', F'⟩
    unfold Fl4Spec.NonDet.when; rw [if_pos ⟨hthe, hxn⟩]; exact hD
  · rw [if_neg h0]
    have hxn : xt.tcbSchedContext ≠ none := by rw [hsct]; simp [optScA, h0]
    refine (WP.spec_ok _).2 ⟨rfl, σ, ?_, H.toB _, MFrA.refl _ _ _ _⟩
    unfold Fl4Spec.NonDet.when; rw [if_neg (fun h => hxn h.2)]; rfl

/-- **`remote_tcb_stall f` stalls nothing after writes off `f`'s `AFFINITY` and `VCPU` words** (module docstring;
A64 P1 `stall_none` at the later state). -/
theorem stall_keepA (a : A) {s s' : S} {B : U64 → Prop} {f : U64} (hT : TcbAddr f)
    (haff : L.mem s (affA f) = L.cpu s) (hv : L.mem s (wa f 3664#u64) = 0#u64)
    (hw : WritesIn st s s' B) (h1 : ¬ B (affA f)) (h2 : ¬ B (wa f 3664#u64)) :
    smp.remote_tcb_stall st ar s' a f = ok (s', a) := by
  have ha : Aligned (affA f) := field_aligned hT (by simp) (by simp)
  have hb : Aligned (wa f 3664#u64) := field_aligned hT (by simp) (by simp)
  refine stall_none ar a (c := L.cpu s') ?_ (L.cur_cpu_eq s') ?_
  · rw [eq_of_spec_fd (obj.Tcb.affinity.spec (L := L) s' f), hw.mem_eq ha h1, haff, hw.2.1]
  · unfold vcpu.bound
    rw [eq_of_spec_fd Fl4ProofsA64.P0.Consts.layout.tcb.VCPU.spec]
    simp only [bind_ok, lift, L.read_eq]
    rw [hw.mem_eq hb h2, hv]

end

end

end Fl4ProofsA64.P3.Sched
