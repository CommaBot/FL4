/-
P3 (AArch64): finish a previous yield before transferring the SC again.
The live arm charges the SC, gives a one-word reply, and clears both links.
-/
import Fl4ProofsA64.P3.ScYieldLinkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4SpecA64 Fl4Spec

noncomputable section
local notation "wa" => core.num.U64.wrapping_add

theorem getScYieldFrom_eqA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    getScObjRef (Z := Unit) SchedContext.scYieldFrom p σ = ({(y.scYieldFrom, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]
  rfl

private theorem yieldCancel_eqA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (ht : x.tcbYieldTo = some p) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), yieldPairStA σ p q x y n false)}, False) := by
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  change (updateSchedContext p _ >>= _) σ = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hs _)]
  exact threadSet_eqSc _ (by rwa [updKSc_kheap, Function.update_of_ne hne])

theorem yieldConsumed_viewWithA (cap : Ticks) (toUs : Ticks → Word64) {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    ∃ tm y', (∀ (f : SchedContext → Option ObjRef), f = SchedContext.scYieldFrom ∨ f = SchedContext.scTcb → f y' = f y) ∧
      schedContextUpdateConsumedWith (Z := Unit) cap toUs p σ =
        ({(tm, updKSc σ p (.schedContext y' n))}, False) := by
  unfold schedContextUpdateConsumedWith
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_pure_bindSc]
  split
  · refine ⟨toUs cap, {y with scConsumed := y.scConsumed - cap}, (fun f h => by rcases h with rfl | rfl <;> rfl), ?_⟩
    change (updateSchedContext p _ >>= _) σ = _
    rw [nd_bind_oneSc (updateSchedContext_eqA hk _)]
    rfl
  · refine ⟨toUs y.scConsumed, {y with scConsumed := 0}, (fun f h => by rcases h with rfl | rfl <;> rfl), ?_⟩
    change (updateSchedContext p _ >>= _) σ = _
    rw [nd_bind_oneSc (updateSchedContext_eqA hk _)]
    rfl

theorem yieldConsumed_viewA {σ : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) :
    ∃ tm y', (∀ (f : SchedContext → Option ObjRef), f = SchedContext.scYieldFrom ∨ f = SchedContext.scTcb → f y' = f y) ∧
      schedContextUpdateConsumed (Z := Unit) p σ =
        ({(tm, updKSc σ p (.schedContext y' n))}, False) := by
  simpa only [schedContextUpdateConsumedWith_eq_l4v] using yieldConsumed_viewWithA maxTicksToUs ticksToUs hk

/-- Reply to a previously identified yielder, or do nothing when the
SC's YIELD_FROM word is zero. -/
def completeScYielderWithA (cap : Ticks) (toUs : Ticks → Word64) (p : ObjRef) : SMonad Unit Unit := do
  let yf ← getScObjRef SchedContext.scYieldFrom p
  NonDet.when (yf ≠ none) <| do
    completeYieldToWith cap toUs (the yf)
    let remaining ← getScObjRef SchedContext.scYieldFrom p
    NonDet.assert (remaining = none)

/-- Reply to a previously identified yielder, or do nothing when the
SC's YIELD_FROM word is zero. -/
def completeScYielderA (p : ObjRef) : SMonad Unit Unit := do
  let yf ← getScObjRef SchedContext.scYieldFrom p
  NonDet.when (yf ≠ none) <| do
    completeYieldTo (the yf)
    let remaining ← getScObjRef SchedContext.scYieldFrom p
    NonDet.assert (remaining = none)

theorem completeScYielderWith_eq_l4vA (p : ObjRef) :
    completeScYielderWithA maxTicksToUs ticksToUs p = completeScYielderA p := by
  simp only [completeScYielderWithA, completeScYielderA, completeYieldToWith_eq_l4v]

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The yielder after the reply: `X0` the zero badge, `X1` the one-word message info, `X2` the consumed time, and
no yield target. -/
def yieldDoneA (x : Tcb) (d : Data) : Tcb :=
  { yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 d) msg_info_register
      (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩) with tcbYieldTo := none }

/-- At a live previous yielder, the reply only extends the scheduler's
write footprint by that TCB's X0, X1 and X2 and its own yield word. -/
theorem yield_complete_liveWithA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (a : A) {sc yf : U64} (hc : sc ∈ Z.C) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hy0 : yf ≠ 0#u64) (hy : L.mem s (scYieldFromA sc) = yf)
    (cap : Ticks) (toUs : Ticks → Word64) (hmax : cap = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = toUs v.bv ⦄) :
    schedcontext.complete_yield_to st ar s a yf ⦃ r => r.2 = a ∧ ∃ σ',
      completeScYielderWithA cap toUs (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ r.1 σ' ∧ StEqA Z.T (L.mem r.1) σ' ∧
      McpRelA Z.T m (L.mem r.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem r.1) σ' ∧
      SSzA σ σ' ∧ σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧
      (∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
        x'.tcbSchedContext = x.tcbSchedContext ∧ x'.tcbState = x.tcbState ∧
        x'.tcbArch.tcbContext.userRegs .faultIP = x.tcbArch.tcbContext.userRegs .faultIP ∧ (t ≠ yf → x' = x)) ∧
      (∀ y n, σ.kheap (scNameA m sc) = some (.schedContext y n) →
        ∃ y', σ'.kheap (scNameA m sc) = some (.schedContext y' n) ∧ y'.scTcb = y.scTcb ∧ y'.scYieldFrom = none) ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA yf b ∨ b = yieldA yf) ∧
      completeYieldToWith (Z := Unit) cap toUs (specPtr yf) σ = ({((), σ')}, False) ∧
      (∀ q, q ≠ scNameA m sc → q ≠ specPtr yf → σ'.kheap q = σ.kheap q) ∧
      (∃ d : Data, (∀ x, σ.kheap (specPtr yf) = some (.tcb x) →
          σ'.kheap (specPtr yf) = some (.tcb (yieldDoneA x d))) ∧
        L.mem r.1 (wa yf 256#u64) = 0#u64 ∧
        (L.mem r.1 (wa yf 264#u64)).bv = messageInfoToData ⟨natToLen 1, 0, 0, 0⟩ ∧
        (L.mem r.1 (wa yf 272#u64)).bv = d)
    ⦄ := by
  let p := scNameA m sc
  let q := specPtr yf
  obtain ⟨y, n, hk, hr⟩ := H.scr.sc sc hc
  change σ.kheap p = some (.schedContext y n) at hk
  have hYF : y.scYieldFrom = some q := by
    have ha : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
    rw [hr.yieldFrom, ← ha, hy, optRefS_ne hy0]
  obtain ⟨t, ht, eq, hyt⟩ := Y.frm sc hc y n hk q hYF
  have e : t = yf := specPtr_inj eq
  subst t
  obtain ⟨x, hx, hxt⟩ := Y.tcb yf ht
  change σ.kheap q = some (.tcb x) at hx
  have hyt' : x.tcbYieldTo = some p := by rw [hxt, hyt]; simp [optScA, hC0 _ hc, p, scNameA_eq]
  have hcn := hC0 sc hc
  have hne : q ≠ p := fun e => by rw [e, hk] at hx; cases hx
  obtain ⟨tm, y', hfields, hup⟩ := yieldConsumed_viewWithA cap toUs hk
  have hf := hfields _ (Or.inl rfl)
  let σ1 := updKSc σ p (.schedContext y' n)
  have hinv : returnConsumedWith (Z := Unit) cap toUs p σ =
      ({(wordsFromTime tm, σ1)}, False) := by
    unfold returnConsumedWith
    rw [nd_bind_oneSc hup]
    rfl
  unfold schedcontext.complete_yield_to
  rw [eq_of_spec_fd (obj.Tcb.is_null.spec yf), bind_ok, decide_eq_false hy0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s yf), bind_ok, hyt, if_pos (bne_iff_ne.2 hcn)]
  refine WP.spec_bind (sc_consumed_msg_frameWithA H hst a hc ht true cap toUs hmax htu) ?_
  rintro s1 ⟨time, σc, hret, H1, S1, hz1, ht1, W1, V1⟩
  change returnConsumedWith (Z := Unit) cap toUs p σ = _ at hret
  rw [hinv] at hret
  have eqpost := Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hret))
  have eσ : σc = σ1 := eqpost.2.symm
  subst σc
  have w1 : WritesIn st s s1 (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA yf b) :=
    W1.mono (fun _ h => h.elim Or.inl (fun e => Or.inr e.2))
  have kept : ∀ t ∈ Z.T, L.mem s1 (yieldA t) = L.mem s (yieldA t) :=
    fun t h => yieldWordKeepA H.toSchedSRN ht w1 h (Or.inr (Or.inr rfl))
  have hz := ht1 yf x hx
  change σ1.kheap q = some (.tcb x) at hz
  let z := yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 (ucast 64 tm)) msg_info_register
    (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩)
  let σ2 := updKSc σ1 q (.tcb z)
  have hreply : replyFromKernel (Z := Unit) q (0, wordsFromTime tm) σ1 = ({((), σ2)}, False) :=
    yield_reply_wordA hz _
  have step := yieldTcbStepA (z := z) hz rfl rfl rfl rfl rfl
  have H2 : SchedSRA st Z m κ s1 σ2 := H1.stable (WritesIn.refl _ (fun _ => False))
    (fun _ h => h.elim) step.1 step.2
  have hT : ∀ t ∈ Z.T, ∀ r, σ.kheap (specPtr t) = some (.tcb r) →
      ∃ r', σ2.kheap (specPtr t) = some (.tcb r') ∧ r'.tcbState = r.tcbState ∧
        r'.tcbMcpriority = r.tcbMcpriority ∧ r'.tcbYieldTo = r.tcbYieldTo ∧ r'.tcbFlags = r.tcbFlags := by
    intro t h r hr
    by_cases e : t = yf
    · subst t
      rw [hx] at hr
      cases hr
      exact ⟨z, updKSc_same _ _ _, rfl, rfl, rfl, rfl⟩
    · exact ⟨r, by simpa [σ2, Function.update_of_ne (fun h => e (specPtr_inj h) : specPtr t ≠ q)] using ht1 t r hr,
        rfl, rfl, rfl, rfl⟩
  have hSc : ∀ c ∈ Z.C, ∃ v k v', σ.kheap (scNameA m c) = some (.schedContext v k) ∧
      σ2.kheap (scNameA m c) = some (.schedContext v' k) ∧ v'.scYieldFrom = v.scYieldFrom := by
    intro c hc'
    by_cases e : c = sc
    · subst c
      exact ⟨y, n, y', hk, by change (updKSc σ1 q (.tcb z)).kheap p = _; rw [updKSc_kheap, Function.update_of_ne hne.symm]; exact updKSc_same _ _ _, hf⟩
    · obtain ⟨v, k, hv, -⟩ := H.scr.sc c hc'
      have hn : scNameA m c ≠ p := fun h => e (H.scp.inj c hc' sc hc h)
      have hq : scNameA m c ≠ q := fun e => by rw [e, hx] at hv; cases hv
      exact ⟨v, k, v, hv, by simpa [σ2, σ1, Function.update_of_ne hn, Function.update_of_ne hq] using hv, rfl⟩
  obtain ⟨M2, Y2⟩ := yieldFrameA M Y
    (fun t h => ⟨yieldWordKeepA H.toSchedSRN ht w1 h (Or.inr (Or.inl rfl)), yieldFlagsKeepA H.toSchedSRN ht w1 h⟩) kept
    (fun t h r hr => by obtain ⟨r', hk', _, hm', hy', hf'⟩ := hT t h r hr; exact ⟨r', hk', hm', hy', hf'⟩) hSc
  have S2 : StEqA Z.T (L.mem s1) σ2 := by
    intro t h r hr
    obtain ⟨r0, hr0, -⟩ := H.sch.tcb t h
    obtain ⟨r', hr', hstate, -⟩ := hT t h r0 hr0
    rw [hr] at hr'
    cases hr'
    rw [hstate]
    exact S1 t h r0 (ht1 t r0 hr0)
  have hy1 := (kept _ ht).trans hyt
  have hz2 : σ2.kheap q = some (.tcb z) := updKSc_same _ _ _
  have hsc2 : σ2.kheap p = some (.schedContext y' n) := by change (updKSc σ1 q (.tcb z)).kheap p = _; rw [updKSc_kheap, Function.update_of_ne hne.symm]; exact updKSc_same _ _ _
  have hy2 : y'.scYieldFrom = some q := hf.trans hYF
  obtain ⟨H3, S3, M3, Y3, hz3, W3⟩ := yield_pair_wordsA H2 S2 M2 Y2 hc ht hC0 hz2 hsc2 (Or.inl ⟨hy1, hy2⟩) false
  unfold schedcontext.cancel_yield_to
  rw [eq_of_spec_fd (obj.Tcb.is_null.spec yf), bind_ok, decide_eq_false hy0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s1 yf), bind_ok, hy1, if_pos (bne_iff_ne.2 hcn)]
  rw [eq_of_spec_fd (obj.Sc.set_yield_from.spec s1 sc _), bind_ok,
    eq_of_spec_fd (obj.Tcb.set_yield_to.spec _ yf _), bind_ok, WP.spec_ok]
  have sz2 : SSzA σ1 σ2 := by
    intro r v k hv
    have hn : r ≠ q := fun e => by rw [e, hz2] at hv; cases hv
    exact ⟨v, by simpa [σ2, Function.update_of_ne hn] using hv⟩
  let σ3 := yieldPairStA σ2 p q z y' n false
  have he3 : σ3.kheap p = some (.schedContext {y' with scYieldFrom := none} n) := by
    change (updKSc (updKSc σ2 p (.schedContext {y' with scYieldFrom := none} n))
      q (.tcb {z with tcbYieldTo := none})).kheap p = _
    rw [updKSc_kheap, Function.update_of_ne hne.symm]
    exact updKSc_same _ _ _
  have cancel := yieldCancel_eqA hz2 hsc2 (show z.tcbYieldTo = some p from hyt')
  have he : completeYieldToWith (Z := Unit) cap toUs q σ = ({((), σ3)}, False) := by
    unfold completeYieldToWith getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hx), hyt']
    change (((schedContextUpdateConsumedWith cap toUs p >>= fun c => replyFromKernel q (0, wordsFromTime c)) >>= _) σ) = _
    rw [nd_bind_assocSc, nd_bind_oneSc hup, nd_bind_oneSc hreply]
    exact cancel
  have far : ∀ r, r ≠ p → r ≠ q → σ3.kheap r = σ.kheap r := fun r hp' hq' => by
    change (updKSc (updKSc σ2 p (.schedContext {y' with scYieldFrom := none} n))
      q (.tcb {z with tcbYieldTo := none})).kheap r = _
    simp only [σ2, σ1, updKSc_kheap, Function.update_of_ne hq', Function.update_of_ne hp']
  have done : ∀ x0, σ.kheap q = some (.tcb x0) → σ3.kheap q = some (.tcb (yieldDoneA x0 (ucast 64 tm))) := by
    intro x0 h0
    rw [hx] at h0
    cases h0
    exact updKSc_same _ _ _
  have regs : ∀ K : U64, K = 256#u64 ∨ K = 264#u64 ∨ K = 272#u64 →
      L.mem (L.wr (L.wr s1 (scYieldFromA sc) (if false then yf else 0#u64)) (yieldA yf) (if false then sc else 0#u64))
        (wa yf K) = L.mem s1 (wa yf K) := by
    intro K hK
    have htA := H.core.tcbs yf ht
    have hb : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> decide
    have h8 : K.val % 8 = 0 := by rcases hK with rfl | rfl | rfl <;> decide
    refine W3.mem_eq (field_aligned htA hb h8) ?_
    rintro (h | h)
    · obtain ⟨hks, hsc'⟩ := yieldTcbOffA H2.toSchedSRN ht hb
      refine not_mwrA hsc' (fun u hu => ?_) hks h
      have field {k : U64} (hk4 : k.val < 4096) (hne' : K.val ≠ k.val) :
          wa yf K ≠ wa u k := field_ne htA (H.core.tcbs u hu) hb hk4 (fun _ => hne')
      refine ⟨field (by decide) ?_, field (by decide) ?_, field (by decide) ?_, field (by decide) ?_⟩ <;>
        rcases hK with rfl | rfl | rfl <;> decide
    · exact field_ne htA htA hb (K2 := 3472#u64) (by decide) (fun _ => by rcases hK with rfl | rfl | rfl <;> decide) h
  obtain ⟨v256, v264, v272⟩ := V1 rfl
  refine ⟨rfl, σ3, ?_, H3, S3, M3, Y3, (hz1.trans sz2).trans hz3, rfl, rfl, ?_, ?_, ?_, he, far, ucast 64 tm, done,
    (regs _ (Or.inl rfl)).trans v256,
    (congrArg (fun w : U64 => w.bv) (regs _ (Or.inr (Or.inl rfl)))).trans v264,
    (congrArg (fun w : U64 => w.bv) (regs _ (Or.inr (Or.inr rfl)))).trans (v272.trans (show ucast 64 time = ucast 64 tm by
      simpa [wordsFromTime] using eqpost.1.symm))⟩
  · unfold completeScYielderWithA
    rw [nd_bind_oneSc (getScYieldFrom_eqA hk), hYF, NonDet.when, if_pos (by simp)]
    rw [show the (some q) = q from rfl, nd_bind_oneSc he, nd_bind_oneSc (getScYieldFrom_eqA he3)]
    exact assert_trueSc rfl σ3
  · intro t ht' x' hk'
    by_cases e : t = yf
    · subst t
      rw [hx] at hk'
      cases hk'
      refine ⟨_, updKSc_same _ _ _, rfl, rfl, ?_, fun h => (h rfl).elim⟩
      simp only [z, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, archTcbContextGet,
        badge_register, msg_info_register]
      rw [Function.update_of_ne (show Register.faultIP ≠ msgInfoRegister by decide),
        Function.update_of_ne (show Register.faultIP ≠ Register.x2 by decide),
        Function.update_of_ne (show Register.faultIP ≠ badgeRegister by decide)]
    · have et : specPtr t ≠ q := fun he => e (specPtr_inj he)
      have ep : specPtr t ≠ p := fun he => by rw [he, hk] at hk'; cases hk'
      refine ⟨x', ?_, rfl, rfl, rfl, fun _ => rfl⟩
      change (updKSc (updKSc σ2 p (.schedContext {y' with scYieldFrom := none} n))
        q (.tcb {z with tcbYieldTo := none})).kheap (specPtr t) = _
      simp only [updKSc_kheap, Function.update_of_ne et, Function.update_of_ne ep]
      simpa [σ2, Function.update_of_ne et] using ht1 t x' hk'
  · intro y0 n0 hk0
    change σ.kheap p = _ at hk0
    rw [hk] at hk0
    cases hk0
    exact ⟨_, he3, hfields _ (Or.inr rfl), rfl⟩
  · exact (w1.trans W3).mono fun b h => by
      rcases h with (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (mwr_back rfl rfl (hz1.trans sz2) w1.1 h)
      · exact Or.inr (Or.inr h)

/-- Legacy YieldTo callers use the port's consumed-time constants. -/
theorem yield_complete_liveA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRA st Z m κ s σ) (hst : StEqA Z.T (L.mem s) σ)
    (M : McpRelA Z.T m (L.mem s) σ) (Y : YieldRelA Z.T Z.C m (L.mem s) σ)
    (a : A) {sc yf : U64} (hc : sc ∈ Z.C) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    (hy0 : yf ≠ 0#u64) (hy : L.mem s (scYieldFromA sc) = yf)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    schedcontext.complete_yield_to st ar s a yf ⦃ r => r.2 = a ∧ ∃ σ',
      completeScYielderA (scNameA m sc) σ = ({((), σ')}, False) ∧
      SchedSRA st Z m κ r.1 σ' ∧ StEqA Z.T (L.mem r.1) σ' ∧
      McpRelA Z.T m (L.mem r.1) σ' ∧ YieldRelA Z.T Z.C m (L.mem r.1) σ' ∧
      SSzA σ σ' ∧ σ'.curThread = σ.curThread ∧ σ'.releaseQueue = σ.releaseQueue ∧
      (∀ t ∈ Z.T, ∀ x, σ.kheap (specPtr t) = some (.tcb x) → ∃ x', σ'.kheap (specPtr t) = some (.tcb x') ∧
        x'.tcbSchedContext = x.tcbSchedContext ∧ (t ≠ yf → x' = x)) ∧
      (∀ y n, σ.kheap (scNameA m sc) = some (.schedContext y n) →
        ∃ y', σ'.kheap (scNameA m sc) = some (.schedContext y' n) ∧ y'.scTcb = y.scTcb ∧ y'.scYieldFrom = none) ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ScConsumedRegsA yf b ∨ b = yieldA yf)
    ⦄ := by
  refine WP.spec_mono (yield_complete_liveWithA H hst M Y a hc hC0 hy0 hy _ _ hmax htu) ?_
  rintro r ⟨ha, τ, e, hS, hSt, hM, hY, sz, ht, hR, tcb, scs, w, _⟩
  rw [completeScYielderWith_eq_l4vA] at e
  refine ⟨ha, τ, e, hS, hSt, hM, hY, sz, ht, hR, ?_, scs, w⟩
  intro u hu z hz
  obtain ⟨z', hz', hsc, _, _, he⟩ := tcb u hu z hz
  exact ⟨z', hz', hsc, he⟩

end

end

end Fl4ProofsA64.P3.Sched
