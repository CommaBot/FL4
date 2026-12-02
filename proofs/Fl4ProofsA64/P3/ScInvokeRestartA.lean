/-
P3 (AArch64): restart and the local invocation arms. Ports x86
ScDecodeSc.bind_ntfn_invoke and unbind_ntfn_invoke with the caller's STATE
word and the notification's SC word explicit.
-/
import Fl4ProofsA64.P3.ScNtfnLinkA
import Fl4ProofsA64.P3.ScSetStateA
import Fl4ProofsA64.P3.ScUnbObjA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

private theorem restartScFrameA {σ σ' : State Unit} {t : ObjRef} {x : Tcb}
    (hk : σ.kheap t = some (.tcb x))
    (hk' : σ'.kheap = (updKSc σ t (.tcb { x with tcbState := .restart })).kheap) :
    (∀ p y n, σ'.kheap p = some (.schedContext y n) ↔ σ.kheap p = some (.schedContext y n)) ∧
      (∀ p y, σ'.kheap p = some (.notification y) ↔ σ.kheap p = some (.notification y)) := by
  have keep : ∀ p o, (∀ y, o ≠ .tcb y) → (σ'.kheap p = some o ↔ σ.kheap p = some o) := by
    intro p o ho
    rw [hk', updKSc_kheap]
    by_cases e : p = t
    · subst p
      rw [Function.update_self, hk]
      constructor <;> intro he <;> exact (ho _ (Option.some.inj he).symm).elim
    · rw [Function.update_of_ne e]
  exact ⟨fun p y n => keep p _ (fun _ e => by cases e), fun p y => keep p _ (fun _ e => by cases e)⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem sRead_sc_heapA {Z : XSetsA} {m : McState} {s s' : S} {σ σ' : State Unit}
    (hks : L.ksb s' = L.ksb s)
    (hK : ∀ p y n, σ'.kheap p = some (.schedContext y n) → σ.kheap p = some (.schedContext y n)) {a : U64} :
    SReadA st Z m s' σ' a → SReadA st Z m s σ a := by
  intro h
  rcases h with ⟨c, hc, o, ho, e⟩ | h | h | h | ⟨c, hc, y, n, hk, ho⟩
  · exact Or.inl ⟨c, hc, o, ho, e.trans (nodeAt_of_ksb hks c o)⟩
  · exact Or.inr (Or.inl (by rwa [hks] at h))
  · exact Or.inr (Or.inr (Or.inl (by rwa [hks] at h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, y, n, hK _ _ _ hk, ho⟩)))

/-- The successful notification Bind and UnbindObject execution arms,
starting at their common Restart operation. -/
theorem sc_ntfn_invokeA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {ct sc n : U64} (hct : ct ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hn0 : n ≠ 0#u64)
    {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    {xn : Notification} (hkn : σ.kheap (specPtr n) = some (.notification xn))
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s σ (nScSc n))
    (bind : Bool) (hni : bind = true → NotIdleScA m (scNameA m sc))
    (hn : bind = false → L.mem s (scWA sc 40#u64) = n) (badge : Badge) (rights : CapRights) :
    (do
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      if bind then schedcontext.bind_ntfn st s1 sc n else schedcontext.unbind_ntfn st s1 sc) ⦃ s' =>
      ∃ σ1 σ', setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
        invokeSchedContext (Z := Unit) (if bind then
          .invokeSchedContextBind (scNameA m sc) (.notificationCap (specPtr n) badge rights)
          else .invokeSchedContextUnbindObject (scNameA m sc) (.notificationCap (specPtr n) badge rights)) σ1 =
          ({([], σ')}, False) ∧
        SchedSRA st Z m κ s' σ' ∧ NtfnScEqA m n (L.mem s') σ' ∧
        WritesIn st s s' (fun a => MWrA (st := st) Z m σ s a ∨ a = stA ct ∨ a = nScSc n) ⦄ := by
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H hst hct hkc hr (ts := .restart) rfl hv) ?_
  rintro s1 ⟨σ1, he, H1, hs1, hk1, w1⟩
  obtain ⟨scK, ntK⟩ := restartScFrameA hkc hk1
  have hkN := (ntK _ _).2 hkn
  have hout1 : ¬ SReadA st Z m s1 σ1 (nScSc n) :=
    fun h => hout (sRead_sc_heapA w1.1 (fun p y k => (scK p y k).1) h)
  have hz : SSzA σ σ1 := fun p y k h => ⟨y, (scK p y k).1 h⟩
  have finish : ∀ {s' : S},
      WritesIn st s1 s' (fun b => MWrA (st := st) Z m σ1 s1 b ∨ b = nScSc n) →
      WritesIn st s s' (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct ∨ b = nScSc n) := by
    intro s' w2
    exact (w1.trans w2).mono fun b h => h.elim (fun h => h.elim (fun x => Or.inl (Or.inr x)) (fun e => Or.inr (Or.inl e))) fun h =>
      h.imp (mwr_back rfl rfl hz w1.1) Or.inr
  cases bind
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hc
    have hk1s := (scK _ _ _).2 hks
    obtain ⟨x1, n1, hks1, hx1⟩ := H1.scr.sc sc hc
    rw [hk1s] at hks1
    cases hks1
    have hn1 : L.mem s1 (scWA sc 40#u64) = n := by
      have e := hx1.ntfn.symm.trans hx.ntfn
      rw [hn rfl, optRefS_ne hn0] at e
      by_cases hz : L.mem s1 (scWA sc 40#u64) = 0#u64
      · rw [hz, optRefS_zero] at e
        cases e
      · rw [optRefS_ne hz] at e
        exact specPtr_inj (Option.some.inj e)
    refine WP.spec_mono (sc_unbind_ntfn_someA H1 hc hsc0 hn0 hal hout1 hn1 hkN) ?_
    rintro s' ⟨σ', hu, H', hn', w2⟩
    refine ⟨σ1, σ', he, ?_, H', hn', finish w2⟩
    change (do schedContextUnbindNtfn (Z := Unit) (scNameA m sc); pure ([] : List Data)) σ1 = _
    rw [nd_bind_oneSc hu]
    rfl
  · simp only [↓reduceIte]
    refine WP.spec_mono (sc_bind_ntfnA H1 hc hsc0 hn0 hal hout1 (hni rfl) hkN) ?_
    rintro s' ⟨σ', hu, H', hn', w2⟩
    refine ⟨σ1, σ', he, ?_, H', hn', finish w2⟩
    change (do schedContextBindNtfn (Z := Unit) (scNameA m sc) (specPtr n); pure ([] : List Data)) σ1 = _
    rw [nd_bind_oneSc hu]
    rfl

/-- Restart the issuer, then execute the local thread UnbindObject arm. -/
theorem sc_unbind_object_restartA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    {ct sc t : U64} (hct : ct ∈ Z.T) (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (ht : t ∈ Z.T)
    {xc : Tcb} (hkc : σ.kheap (specPtr ct) = some (.tcb xc)) (hr : runnable xc.tcbState = true)
    (hne : t ≠ ct) (hb : L.mem s (scTcbA sc) = t) (hs : L.mem s (scA t) = sc)
    (hon : L.mem s (affA t) = L.cpu s) :
    (do
      let s1 ← sched.set_thread_state st s ct sched.TS_RESTART
      schedcontext.unbind_tcb st s1 sc) ⦃ s' => ∃ σ1 σ' Q' R',
        setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
        invokeSchedContext (Z := Unit) (.invokeSchedContextUnbindObject (scNameA m sc) (.threadCap (specPtr t))) σ1 =
          ({([], σ')}, False) ∧
        SchedSRA st { Z with Q := Q', R := R' } m κ s' σ' ∧
        WritesIn st s s' (fun a => MWrA (st := st) Z m σ s a ∨ a = stA ct) ⦄ := by
  have hv : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  refine WP.spec_bind (sc_set_runnable_stateA H hst hct hkc hr (ts := .restart) rfl hv) ?_
  rintro s1 ⟨σ1, he, H1, hst1, hk1, w1⟩
  obtain ⟨scK, -⟩ := restartScFrameA hkc hk1
  have hz : SSzA σ σ1 := fun p y k h => ⟨y, (scK p y k).1 h⟩
  obtain ⟨xs, n, hks, hx⟩ := H.scr.sc sc hc
  have hks1 := (scK _ _ _).2 hks
  obtain ⟨xs1, n1, hks1', hx1⟩ := H1.scr.sc sc hc
  rw [hks1] at hks1'
  cases hks1'
  have ht0 := (tcb_ne01Sc (H.core.tcbs t ht)).1
  have hb1 : L.mem s1 (scTcbA sc) = t := by
    have h := hx1.tcb.symm.trans hx.tcb
    rw [← scTcbA_eqSc, hb, optRefS_ne ht0] at h
    by_cases hz : L.mem s1 (scTcbA sc) = 0#u64
    · rw [hz, optRefS_zero] at h
      cases h
    · rw [optRefS_ne hz] at h
      exact specPtr_inj (Option.some.inj h)
  obtain ⟨xt, htK, htSc⟩ := H.sch.tcb t ht
  obtain ⟨yt, hyK, hySc⟩ := H1.sch.tcb t ht
  have hp : specPtr t ≠ specPtr ct := fun h => hne (specPtr_inj h)
  rw [hk1, updKSc_kheap, Function.update_of_ne hp, htK] at hyK
  cases hyK
  have hs1 : L.mem s1 (scA t) = sc := by
    have h := hySc.symm.trans (htSc.trans (congrArg (optScA m) hs))
    unfold optScA at h
    rw [if_neg hsc0] at h
    by_cases h0 : L.mem s1 (scA t) = 0#u64
    · rw [if_pos h0] at h
      cases h
    · rw [if_neg h0] at h
      exact scRenA_inj m (H1.sch.scOff _ (H1.rest.scMem t ht h0)) (H.sch.scOff _ hc) (Option.some.inj h)
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := by
    rw [H.aff_eq H1 ht ht, H.cpu_eq H1]
    exact hon
  refine WP.spec_mono (sc_unbind_object_threadA H1 hst1 hc hsc0 ht hb1 hs1 hon1) ?_
  rintro s' ⟨σ', Q', R', hu, H', F⟩
  refine ⟨σ1, σ', Q', R', he, hu, H', (w1.trans F.wr).mono ?_⟩
  intro b hb'
  exact hb'.elim (fun h => h.imp Or.inr id) (fun h => Or.inl (mwr_back rfl rfl hz w1.1 h))

end

end

end Fl4ProofsA64.P3.Sched
