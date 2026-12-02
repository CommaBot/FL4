/-
P3 (AArch64): the notification and SC updates in Bind and Unbind.
The spec calculations port x86 ScNtfnBind.bind_ntfn_refines and
unbind_ntfn_refines. The explicit notification effect is outside SKeepA.
-/
import Fl4ProofsA64.P3.ScUnbInvokeA
import Fl4ProofsA64.P3.ScDonA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section
open Fl4SpecA64

/-- The SC and notification fields change together. -/
def scNtfnLinkStA (σ : State Unit) (p q : ObjRef) (xs : SchedContext) (ns : Nat)
    (xn : Notification) (bind : Bool) : State Unit :=
  updKSc (updKSc σ q (.notification { xn with ntfnSc := if bind then some p else none })) p
    (.schedContext { xs with scNtfn := if bind then some q else none } ns)

theorem setNtfnSc_eqA {σ : State Unit} {q : ObjRef} {x : Notification}
    (hk : σ.kheap q = some (.notification x)) (v : Option ObjRef) :
    setNtfnObjRef (Z := Unit) ntfnScUpdate q v σ =
      ({((), updKSc σ q (.notification { x with ntfnSc := v }))}, False) := by
  unfold setNtfnObjRef updateSkObjRef
  rw [nd_bind_oneSc (getSimpleKo_ntfnSc hk)]
  unfold setSimpleKo
  rw [nd_bind_oneSc (getObject_eqSc hk)]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit) (isSimpleType (.notification x)) σ =
    ({((), σ)}, False) by simp [Fl4Spec.NonDet.assert, isSimpleType, aType])]
  rw [nd_bind_oneSc (show Fl4Spec.NonDet.assert (σ := State Unit)
    (partialInv KernelObject.notification (.notification x) ≠ none) σ = ({((), σ)}, False) by
      simp [Fl4Spec.NonDet.assert, partialInv_ntfnSc])]
  exact setObject_eqSc hk rfl

theorem getScNtfn_eqA {σ : State Unit} {p : ObjRef} {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap p = some (.schedContext xs ns)) :
    getScObjRef (Z := Unit) SchedContext.scNtfn p σ = ({(xs.scNtfn, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]
  rfl

private theorem link_pair_eqA {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat}
    {xn : Notification} (hs : σ.kheap p = some (.schedContext xs ns)) (hn : σ.kheap q = some (.notification xn))
    (b : Bool) :
    (do
      setNtfnObjRef (Z := Unit) ntfnScUpdate q (if b then some p else none)
      setScObjRef (Z := Unit) scNtfnUpdate p (if b then some q else none)) σ =
      ({((), scNtfnLinkStA σ p q xs ns xn b)}, False) := by
  have hpq : p ≠ q := by intro e; rw [e, hn] at hs; cases hs
  rw [nd_bind_oneSc (setNtfnSc_eqA hn _)]
  exact updateSchedContext_eqA (by rwa [updKSc_kheap, Function.update_of_ne hpq]) _

theorem schedContextBindNtfn_eqA {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat}
    {xn : Notification} (hs : σ.kheap p = some (.schedContext xs ns)) (hn : σ.kheap q = some (.notification xn)) :
    schedContextBindNtfn (Z := Unit) p q σ = ({((), scNtfnLinkStA σ p q xs ns xn true)}, False) :=
  link_pair_eqA hs hn true

theorem schedContextUnbindNtfn_someA {σ : State Unit} {p q : ObjRef} {xs : SchedContext} {ns : Nat}
    {xn : Notification} (hs : σ.kheap p = some (.schedContext xs ns)) (hn : σ.kheap q = some (.notification xn))
    (hh : xs.scNtfn = some q) :
    schedContextUnbindNtfn (Z := Unit) p σ = ({((), scNtfnLinkStA σ p q xs ns xn false)}, False) := by
  unfold schedContextUnbindNtfn
  rw [nd_bind_oneSc (getScNtfn_eqA hs), hh]
  exact link_pair_eqA hs hn false

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

private theorem scRel_set_ntfnA {ii : Prop} {s : S} {sc : U64} {xs : SchedContext} {ns : Nat}
    (h : ScRelWA st ii s sc xs ns) (v : U64) :
    let s' := L.wr s (scWA sc 40#u64) v
    ScRelWA st ii s' sc { xs with scNtfn := optRefS v } ns ∧ WritesIn st s s' (ScObjA sc ns) := by
  intro s'
  obtain ⟨hR, hp, hm, hw, hwr, hf⟩ := h.wr_hdr (K := 40#u64) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) v
  have keep : ∀ k : U64, k.val < 96 → k.val % 8 = 0 → k.val ≠ 40 →
      L.mem s' (scWA sc k) = L.mem s (scWA sc k) :=
    fun k h1 h2 h3 => hw k h1 h2 (fun e => h3 (by subst e; simp))
  refine ⟨⟨h.pl, by rw [hp]; exact h.period, by rw [keep 8#u64 (by simp) (by simp) (by simp)]; exact h.consumed,
    by rw [keep 24#u64 (by simp) (by simp) (by simp)]; exact h.tcb,
    by rw [keep 32#u64 (by simp) (by simp) (by simp)]; exact h.reply, by rw [hwr],
    by rw [keep 48#u64 (by simp) (by simp) (by simp)]; exact h.badge,
    by rw [keep 56#u64 (by simp) (by simp) (by simp)]; exact h.yieldFrom,
    by rw [keep 64#u64 (by simp) (by simp) (by simp)]; exact h.sporadic,
    fun h0 => by rw [hm]; exact h.spor (by rwa [keep 64#u64 (by simp) (by simp) (by simp)] at h0),
    fun h0 => by rw [hm]; exact h.idle h0, by rw [hm]; exact h.max, fun ha => ?_⟩, hf⟩
  have ha' : (L.rmax s sc).val ≠ 0 := by rwa [hm] at ha
  have h1 := h.act ha'
  exact ⟨(hR ha').1, by rw [hp]; exact h1.period,
    by rw [keep 8#u64 (by simp) (by simp) (by simp)]; exact h1.consumed,
    by rw [keep 24#u64 (by simp) (by simp) (by simp)]; exact h1.tcb,
    by rw [keep 32#u64 (by simp) (by simp) (by simp)]; exact h1.reply, by rw [hwr],
    by rw [keep 48#u64 (by simp) (by simp) (by simp)]; exact h1.badge,
    by rw [keep 56#u64 (by simp) (by simp) (by simp)]; exact h1.yieldFrom,
    by rw [keep 64#u64 (by simp) (by simp) (by simp)]; exact h1.sporadic,
    by rw [hm]; exact h1.max, by rw [(hR ha').2]; exact h1.refills⟩

private theorem ntfnLinkFramesA {σ : State Unit} {q : ObjRef} {x : Notification}
    (h : σ.kheap q = some (.notification x)) (v : Option ObjRef) :
    let σ' := updKSc σ q (.notification { x with ntfnSc := v })
    (∀ p y n, σ'.kheap p = some (.schedContext y n) ↔ σ.kheap p = some (.schedContext y n)) ∧
    (∀ p y, σ'.kheap p = some (.tcb y) ↔ σ.kheap p = some (.tcb y)) := by
  intro σ'
  have kept : ∀ p o, (∀ z, o ≠ .notification z) → (σ'.kheap p = some o ↔ σ.kheap p = some o) := by
    intro p o ho
    by_cases e : p = q
    · subst p
      rw [h]
      have hq : σ'.kheap q = some (.notification { x with ntfnSc := v }) := by simp [σ', updKSc]
      rw [hq]
      constructor <;> intro e <;> exact (ho _ (Option.some.inj e).symm).elim
    · simp only [σ', updKSc_kheap, Function.update_of_ne e]
  exact ⟨fun p y n => kept p _ (fun _ e => by cases e), fun p y => kept p _ (fun _ e => by cases e)⟩

private theorem scInv_set_ntfnA {m : McState} {σ : State Unit} (H : ScInvA m σ)
    {q : ObjRef} {x : Notification} (hk : σ.kheap q = some (.notification x))
    (v : Option ObjRef) (hv : ∀ p, v = some p → NotIdleScA m p) :
    ScInvA m (updKSc σ q (.notification { x with ntfnSc := v })) := by
  let σ' := updKSc σ q (.notification { x with ntfnSc := v })
  obtain ⟨scK, tK⟩ := ntfnLinkFramesA hk v
  have hn : ∀ p y, σ'.kheap p = some (.notification y) →
      (p = q ∧ y.ntfnSc = v) ∨ σ.kheap p = some (.notification y) := by
    intro p y h
    by_cases e : p = q
    · subst p
      rw [show σ'.kheap q = some (.notification { x with ntfnSc := v }) by simp [σ', updKSc]] at h
      cases h
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (by simpa [σ', updKSc_kheap, Function.update_of_ne e] using h)
  have hrel := H.relKeep (σ' := σ') rfl
    (fun u _ y hy => ⟨y, (tK u y).2 hy, rfl⟩) (fun u _ z p hu hz => by
      obtain ⟨y, k, hy, -⟩ := H.back u z p hu hz
      exact ((scK p y k).2 hy).trans hy.symm)
  refine ⟨fun p y n h => H.refills p y n ((scK p y n).1 h), fun p y n h => H.rr p y n ((scK p y n).1 h),
    ?_, ?_, hrel.1, hrel.2, ?_, fun u y p hy hp => H.tcbScNotIdle u y p ((tK u y).1 hy) hp⟩
  · intro p y hy
    rcases hn p y hy with ⟨-, e⟩ | h
    · intro hh; exact (hv _ (e.symm.trans hh)).1 rfl
    · exact H.ntfnIdle p y h
  · intro p y hy c hc
    rcases hn p y hy with ⟨-, e⟩ | h
    · intro hh; exact (hv _ (e.symm.trans hh)).2 c hc rfl
    · exact H.ntfnIdleOf p y h c hc
  · intro u y p hy hp
    obtain ⟨z, k, h, hb⟩ := H.back u y p ((tK u y).1 hy) hp
    exact ⟨z, k, (scK p z k).2 h, hb⟩

private theorem sched_ntfn_onlyA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {q : ObjRef} {xn : Notification}
    (hk : σ.kheap q = some (.notification xn)) (v : Option ObjRef)
    (hni : ∀ p, v = some p → NotIdleScA m p) :
    SchedSRA st Z m κ s (updKSc σ q (.notification { xn with ntfnSc := v })) := by
  let σ' := updKSc σ q (.notification { xn with ntfnSc := v })
  obtain ⟨sK, tK⟩ := ntfnLinkFramesA hk v
  have hsc : ∀ c ∈ Z.C, σ'.kheap (scNameA m c) = σ.kheap (scNameA m c) := by
    intro c hc
    obtain ⟨x, n, hs, -⟩ := H.scr.sc c hc
    exact ((sK _ x n).2 hs).trans hs.symm
  have rd : RdA σ' := by
    intro t x hx hcl u p y n hu hup hy ha hnr
    exact H.rd t x ((tK t x).1 hx) hcl u p y n ((tK t u).1 hu) hup ((sK p y n).1 hy) ha hnr
  have run : RunQA σ' := by
    refine ⟨fun d p u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hr⟩ := H.run.1 d p u hu
      exact ⟨x, (tK u x).2 hx, hr⟩
    · obtain ⟨x, hx, hr⟩ := H.run.2 u hu
      exact ⟨x, (tK u x).2 hx, hr⟩
  exact H.rebuild (Q' := Z.Q) rfl rfl (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) hsc (fun t _ x hx => ⟨x, (tK (specPtr t) x).2 hx, rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H.sch.act H.actOn rd (scInv_set_ntfnA H.inv hk v hni)
    H.core H.rest.rq H.rest.rqDom rfl run

private theorem set_sc_ntfn_stepA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {xs : SchedContext} {ns : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (n : U64) :
    let s' := L.wr s (scWA sc 40#u64) n
    let σ' := updKSc σ (scNameA m sc) (.schedContext { xs with scNtfn := optRefS n } ns)
    SchedSRA st Z m κ s' σ' ∧ WritesIn st s s' (ScObjA sc ns) := by
  intro s' σ'
  obtain ⟨x, k, h, hx⟩ := H.scr.sc sc hc
  rw [hk] at h
  cases h
  obtain ⟨hx', hw⟩ := scRel_set_ntfnA hx n
  have e : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
  have h40 := hx.hdr (K := 40#u64) (by simp) (by simp)
  have h16 := hx.hdr (K := 16#u64) (by simp) (by simp)
  obtain ⟨-, -, hfit⟩ := hx.bounds
  have hcc : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) := by
    rw [e]
    refine L.mem_wr_ne h40.1 h16.1 ?_
    rw [scWA_val (sc := sc) (K := 40#u64) (by simp; omega),
      scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
    simp
  exact ⟨H.scObjA hc hk hw hx' rfl rfl rfl rfl hcc, hw⟩

private theorem sc_ntfn_linksA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {sc n : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hn0 : n ≠ 0#u64)
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s σ (nScSc n))
    {xs : SchedContext} {ns : Nat} {xn : Notification}
    (hks : σ.kheap (scNameA m sc) = some (.schedContext xs ns)) (hkn : σ.kheap (specPtr n) = some (.notification xn))
    (b : Bool) (hni : b = true → NotIdleScA m (scNameA m sc)) :
    let s' := L.wr (L.wr s (nScSc n) (if b then sc else 0#u64)) (scWA sc 40#u64) (if b then n else 0#u64)
    let σ' := scNtfnLinkStA σ (scNameA m sc) (specPtr n) xs ns xn b
    SchedSRA st Z m κ s' σ' ∧ NtfnScEqA m n (L.mem s') σ' ∧
      WritesIn st s s' (fun a => MWrA (st := st) Z m σ s a ∨ a = nScSc n) := by
  let nv := if b then sc else 0#u64
  let sv := if b then n else 0#u64
  let np := if b then some (scNameA m sc) else none
  let sp := if b then some (specPtr n) else none
  let s1 := L.wr s (nScSc n) nv
  let σ1 := updKSc σ (specPtr n) (.notification { xn with ntfnSc := np })
  have eNp : optScA m nv = np := by cases b <;> simp [nv, np, optScA, hsc0, scNameA_eq]
  have eSp : optRefS sv = sp := by cases b <;> simp [sv, sp, optRefS, hn0]
  have w1 : WritesIn st s s1 (· = nScSc n) := writesIn_wr hal
  have hS : SStepA σ σ :=
    ⟨SFixA.refl σ, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx, rfl, rfl, rfl⟩,
      fun _ _ _ _ => rfl, fun _ x hx => ⟨x, hx⟩, fun _ x hx => ⟨x, hx, rfl⟩⟩
  have H1 := H.stable w1 (fun _ e => e ▸ hout) hS
    (fun q x y hx hy => by rw [hx] at hy; cases hy; exact Or.inl ⟨rfl, id⟩)
  have H2 : SchedSRA st Z m κ s1 σ1 := sched_ntfn_onlyA H1 hkn np (by
    intro p hp
    cases b
    · simp [np] at hp
    · change some (scNameA m sc) = some p at hp
      cases hp
      exact hni rfl)
  have hks1 := ((ntfnLinkFramesA hkn np).1 _ xs ns).2 hks
  obtain ⟨H3, w3⟩ := set_sc_ntfn_stepA H2 hc hks1 sv
  have hfoot : ¬ ScObjA sc ns (nScSc n) := fun hab => hout
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨sc, hc, xs, ns, hks, hab⟩))))
  have hpq : specPtr n ≠ scNameA m sc := by intro e; rw [e, hks] at hkn; cases hkn
  refine ⟨?_, ?_, (w1.trans w3).mono fun a ha => ha.elim Or.inr (fun hh => Or.inl (mwr_scObj hc hks hh))⟩
  · change SchedSRA st Z m κ (L.wr s1 (scWA sc 40#u64) sv)
      (updKSc σ1 (scNameA m sc) (.schedContext { xs with scNtfn := sp } ns))
    rw [← eSp]
    exact H3
  · refine ⟨{ xn with ntfnSc := np }, ?_, ?_⟩
    · simp [scNtfnLinkStA, updKSc_kheap, hpq, np]
    · change np = optScA m (L.mem (L.wr s1 (scWA sc 40#u64) sv) (nScSc n))
      rw [w3.mem_eq hal hfoot, L.mem_wr_same hal]
      exact eNp.symm

/-- Notification Bind writes both links, with the notification word explicit
in the footprint alongside the scheduler words. -/
theorem sc_bind_ntfnA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {sc n : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hn0 : n ≠ 0#u64)
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s σ (nScSc n))
    (hni : NotIdleScA m (scNameA m sc)) {xn : Notification}
    (hkn : σ.kheap (specPtr n) = some (.notification xn)) :
    schedcontext.bind_ntfn st s sc n ⦃ s' => ∃ σ',
      schedContextBindNtfn (Z := Unit) (scNameA m sc) (specPtr n) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ NtfnScEqA m n (L.mem s') σ' ∧
      WritesIn st s s' (fun a => MWrA (st := st) Z m σ s a ∨ a = nScSc n) ⦄ := by
  obtain ⟨xs, ns, hks, -⟩ := H.scr.sc sc hc
  unfold schedcontext.bind_ntfn
  refine WP.spec_bind (obj.Ntfn.set_sc.wr s n sc) ?_
  rintro _ rfl
  refine WP.spec_mono (obj.Sc.set_ntfn.wr _ sc n) ?_
  rintro _ rfl
  refine ⟨_, schedContextBindNtfn_eqA hks hkn, ?_⟩
  simpa only [scNtfnA, ntfnScA, scWA, nScSc, layout.sc.NTFN, ↓reduceIte] using
    sc_ntfn_linksA H hc hsc0 hn0 hal hout hks hkn true (fun _ => hni)

/-- Live notification Unbind clears both links. -/
theorem sc_unbind_ntfn_someA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) {sc n : U64} (hc : sc ∈ Z.C) (hsc0 : sc ≠ 0#u64) (hn0 : n ≠ 0#u64)
    (hal : Aligned (nScSc n)) (hout : ¬ SReadA st Z m s σ (nScSc n)) (hw : L.mem s (scWA sc 40#u64) = n)
    {xn : Notification} (hkn : σ.kheap (specPtr n) = some (.notification xn)) :
    schedcontext.unbind_ntfn st s sc ⦃ s' => ∃ σ',
      schedContextUnbindNtfn (Z := Unit) (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ s' σ' ∧ NtfnScEqA m n (L.mem s') σ' ∧
      WritesIn st s s' (fun a => MWrA (st := st) Z m σ s a ∨ a = nScSc n) ⦄ := by
  obtain ⟨xs, ns, hks, hx⟩ := H.scr.sc sc hc
  have hn : xs.scNtfn = some (specPtr n) := by rw [hx.ntfn, hw, optRefS_ne hn0]
  unfold schedcontext.unbind_ntfn
  refine WP.spec_bind (obj.Sc.is_null.spec sc) ?_
  rintro _ rfl
  simp only [decide_eq_false hsc0, Bool.false_eq_true, ↓reduceIte]
  refine WP.spec_bind (obj.Sc.ntfn.valA s sc) ?_
  rintro _ rfl
  rw [hw]
  rw [show (n != 0#u64) = true from bne_iff_ne.2 hn0]
  simp only [↓reduceIte]
  refine WP.spec_bind (obj.Ntfn.set_sc.wr (st := st) s n 0#u64) ?_
  rintro _ rfl
  refine WP.spec_mono (obj.Sc.set_ntfn.wr _ sc 0#u64) ?_
  rintro _ rfl
  refine ⟨_, schedContextUnbindNtfn_someA hks hkn hn, ?_⟩
  simpa only [scNtfnA, ntfnScA, scWA, nScSc, layout.sc.NTFN, Bool.false_eq_true, ↓reduceIte] using
    sc_ntfn_linksA H hc hsc0 hn0 hal hout hks hkn false (by simp)

end

end

end Fl4ProofsA64.P3.Sched
