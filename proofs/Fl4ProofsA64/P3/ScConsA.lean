/-
P3 (aarch64, A64-P3-MCS gen 9): **`schedcontext::update_consumed` refines `sched_context_update_consumed`** on
`SchedSRA` (x86 `P3/ScConsumed`'s `update_consumed_refines`, ported; ruling 01:09Z gen-9 item 1, the standalone op
the IPC line's timeout-fault message reads).

* **`SchedSRA.scObjA`** (x86 `Inv.scUpd` with `SchedRel.set_sc_consumed`'s relation part): replacing one related SC's
  object by one with the same refills, refill max, period and TCB, FL4 writing inside that SC object only (the `CORE`
  word kept), keeps `SchedSRA` (same `Z`).
* **`update_consumed_refinesA`** (x86 `update_consumed_refines`): for a related SC, the single never-failing outcome
  `(v.bv, σ')` of `schedContextUpdateConsumed`, `SchedSRA` after, FL4 writing the SC's `CONSUMED` word only, and the
  spec changing only that SC's `scConsumed` (`σ' = updKSc σ …`, so every other object, the machine state and every
  scalar are kept).
* **`update_consumed_tcbA`**: the same for the SC of a TCB `t ∈ Z.T` whose `SC` word is not null (the shape of the
  IPC line's `TimeoutScOpA`, ruling item 1's fallback statement).

* `fl4_update_consumed_refinesA`: the same update on the FL4 cap and
  conversion, using [P] `Fl4TicksToUsAgreeA`.

Legacy hypotheses (x86's): `hmax : maxTicksToUs = U64::MAX` (FL4 caps the consumed time
at `U64::MAX` ticks; the spec's `maxTicksToUs` is opaque — see the gen-9 handoff: C seL4's AArch64
`getMaxTicksToUs()` is `UINT64_MAX / ticks-per-µs`, so this fixes the opaque constant to FL4's choice), `htu`
(FL4's `ticks_to_us` is the spec's `ticksToUs`).
-/
import Fl4ProofsA64.P3.ScTailA
import Fl4SpecA64.Ext.SchedControl
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Sched
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **One SC object replaced, its refills / max / period / TCB kept** (module docstring). -/
theorem SchedSRA.scObjA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s s' : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C)
    {x x' : Fl4SpecA64.SchedContext} {n : Nat} (hk : σ.kheap (scNameA m sc) = some (.schedContext x n))
    (hw : WritesIn st s s' (ScObjA sc n)) (hx' : ScRelWA st (IdleScA m sc) s' sc x' n)
    (e1 : x'.scRefills = x.scRefills) (e2 : x'.scRefillMax = x.scRefillMax) (e3 : x'.scPeriod = x.scPeriod)
    (e4 : x'.scTcb = x.scTcb) (hcc : L.mem s' (scCoreA sc) = L.mem s (scCoreA sc)) :
    SchedSRA st Z m κ s' (updKSc σ (scNameA m sc) (.schedContext x' n)) := by
  set σ' := updKSc σ (scNameA m sc) (.schedContext x' n) with hσ'
  have hr56 : layout.node.REPROGRAM.val = 56 := by unfold layout.node.REPROGRAM; rfl
  have hw' : WritesIn st s s' (fun b => ScFootA Z.C m σ b ∨ b = L.nodeAt s (L.cpu s) layout.node.REPROGRAM) :=
    hw.mono fun b hb => Or.inl ⟨sc, hc, x, n, hk, hb⟩
  obtain ⟨nK, gK, tK⟩ := H.keepW hw' (by rw [hr56]; omega) (fun b hb => hb)
  have hkN' : σ'.kheap (scNameA m sc) = some (.schedContext x' n) := by simp [σ', updKSc]
  have hne : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → q ≠ scNameA m sc :=
    fun q o hq ho e => by rw [e, hk] at hq; cases hq; exact ho x n rfl
  have hobj : ∀ q o, σ.kheap q = some o → (∀ y k, o ≠ .schedContext y k) → σ'.kheap q = some o :=
    fun q o hq ho => by simp [σ', updKSc, hne q o hq ho, hq]
  have hkt : ∀ q u, σ.kheap q = some (.tcb u) → σ'.kheap q = some (.tcb u) :=
    fun q u hq => hobj q _ hq (fun _ _ h => by cases h)
  have hkt' : ∀ q u, σ'.kheap q = some (.tcb u) → σ.kheap q = some (.tcb u) := by
    intro q u hq
    by_cases e : q = scNameA m sc
    · rw [e] at hq; simp [σ', updKSc] at hq
    · simpa [σ', updKSc, e] using hq
  have hSC : ∀ p y k, σ'.kheap p = some (.schedContext y k) →
      σ.kheap p = some (.schedContext y k) ∨ (p = scNameA m sc ∧ y = x' ∧ k = n) := by
    intro p y k hp
    by_cases e : p = scNameA m sc
    · rw [e] at hp; simp [σ', updKSc] at hp; exact Or.inr ⟨e, hp.1.symm, hp.2.symm⟩
    · left; simpa [σ', updKSc, e] using hp
  have hact' : Fl4SpecA64.scActive x' = Fl4SpecA64.scActive x := by
    simp [Fl4SpecA64.scActive, Fl4SpecA64.activeSc, e2]
  have hhd : Fl4SpecA64.refillHd x' = Fl4SpecA64.refillHd x := by simp [Fl4SpecA64.refillHd, e1]
  -- `specRtA` of a TCB bound to an active SC
  have hrt : ∀ u xu p y k, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p →
      σ.kheap p = some (.schedContext y k) → Fl4SpecA64.scActive y = true → specRtA σ' u = specRtA σ u := by
    intro u xu p y k hu hp hy ha
    have hne0 := H.inv.ne hy ha
    rw [specRtA_of hu hp hy hne0]
    by_cases e : p = scNameA m sc
    · subst e; rw [hk] at hy; cases hy
      rw [specRtA_of (hkt _ _ hu) hp hkN' (by rw [e1]; exact hne0), hhd]
    · rw [specRtA_of (hkt _ _ hu) hp (by simpa [σ', updKSc, e] using hy) hne0]
  have hinv : ScInvA m σ' := by
    refine ⟨fun p y k hy ha hp => ?_, fun p y k hy ha hp => ?_, fun q z hz => H.inv.ntfnIdle q z ?_,
      fun q z hz => H.inv.ntfnIdleOf q z ?_, fun u hu => ?_, ?_, fun u xu p hu hp => ?_,
      fun u xu p hu hp => H.inv.tcbScNotIdle u xu p (hkt' _ _ hu) hp⟩
    · rcases hSC p y k hy with h | ⟨-, ey, -⟩
      · exact H.inv.refills p y k h ha hp
      · rw [ey] at ha hp ⊢
        have := H.inv.refills _ x n hk (by rw [← hact']; exact ha) (by rw [← e3]; exact hp)
        unfold RefOKA at this ⊢; rw [e1, hhd]; exact this
    · rcases hSC p y k hy with h | ⟨ep, ey, -⟩
      · exact H.inv.rr p y k h ha hp
      · subst ep; rw [ey] at ha hp ⊢
        have := H.inv.rr _ x n hk (by rw [← hact']; exact ha) (by rw [← e3]; exact hp)
        unfold RRokA at this ⊢; rw [e1, hhd]; exact this
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · by_cases e : q = scNameA m sc
      · rw [e] at hz; simp [σ', updKSc] at hz
      · simpa [σ', updKSc, e] using hz
    · obtain ⟨xu, p, y, k, h1, h2, h3, h4⟩ := H.inv.relSc u hu
      by_cases e : p = scNameA m sc
      · rw [e, hk] at h3; cases h3
        exact ⟨xu, p, x', n, hkt _ _ h1, h2, by rw [e]; exact hkN', by rw [hact']; exact h4⟩
      · exact ⟨xu, p, y, k, hkt _ _ h1, h2, by simpa [σ', updKSc, e] using h3, h4⟩
    · show σ.releaseQueue.Pairwise _
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) H.inv.sorted
      obtain ⟨xa, pa, ya, ka, a1, a2, a3, a4⟩ := H.inv.relSc a ha
      obtain ⟨xb, pb, yb, kb, b1, b2, b3, b4⟩ := H.inv.relSc b hb
      rw [hrt a xa pa ya ka a1 a2 a3 a4, hrt b xb pb yb kb b1 b2 b3 b4]; exact hab
    · obtain ⟨y, k, hy, hyu⟩ := H.inv.back u xu p (hkt' _ _ hu) hp
      by_cases e : p = scNameA m sc
      · subst e; rw [hk] at hy; cases hy
        exact ⟨x', n, by simp [σ', updKSc], by rw [e4]; exact hyu⟩
      · exact ⟨y, k, by simpa [σ', updKSc, e] using hy, hyu⟩
  have hrd : RdA σ' := by
    intro u xu hu hc x0 scp y k h1 h2 h3 h4 h5
    have hu0 := hkt' _ _ hu
    have h10 := hkt' _ _ h1
    by_cases e : scp = scNameA m sc
    · rw [e, hkN'] at h3; cases h3
      have := H.rd u xu hu0 hc x0 _ x n h10 (by rw [h2, e]) hk (by rw [← hact']; exact h4) h5
      unfold releasedSc at this ⊢; rw [hhd]; exact this
    · exact H.rd u xu hu0 hc x0 scp y k h10 h2 (by simpa [σ', updKSc, e] using h3) h4 h5
  have hkc : ∀ c ∈ Z.C, ∀ y k, σ.kheap (scNameA m c) = some (.schedContext y k) →
      ∃ y', σ'.kheap (scNameA m c) = some (.schedContext y' k) := by
    intro c _ y k hy
    by_cases e : scNameA m c = scNameA m sc
    · rw [e, hk] at hy; cases hy; exact ⟨x', by rw [e]; simp [σ', updKSc]⟩
    · exact ⟨y, by simpa [σ', updKSc, e] using hy⟩
  obtain ⟨hS, hP⟩ := H.scr.upd H.scp hc hk hw hx'
  have tw : ∀ t ∈ Z.T, ∀ K : U64, (K = 3520#u64 ∨ K = 3448#u64 ∨ K = 3432#u64 ∨ K = 3464#u64 ∨ K = 3592#u64 ∨
      K = 3480#u64 ∨ K = 3488#u64) → L.mem s' (wa t K) = L.mem s (wa t K) := fun t ht K hK =>
    tK t ht K (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hcore : SchedCoreA st Z.T Z.Cs s' Z.Q Z.R :=
    H.core.agree hw.1 (fun u hu => ⟨tw u hu 3480#u64 (by simp), tw u hu 3488#u64 (by simp)⟩)
      (fun c hc o h1 h2 h3 => nK c hc o h1 h2 (by rw [hr56]; omega)) (fun u hu => tw u hu 3592#u64 (by simp))
      (fun u hu => tw u hu 3520#u64 (by simp)) (fun u hu => tw u hu 3448#u64 (by simp))
  refine H.rebuildS (Q' := Z.Q) hw.1 hw.2.1 (fun c hc o h1 h2 h3 h4 => nK c hc o (by omega) h2 (by rw [hr56]; exact h4))
    (fun K hK => gK K (by rcases hK with rfl | rfl <;> simp) (by rcases hK with rfl | rfl <;> simp))
    (fun t ht K hK => tw t ht K (by rcases hK with h | h | h | h <;> simp [h])) hS hP
    (fun t ht u hu => ⟨u, hkt _ u hu, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by
      show σ.reprogramTimer = _
      rw [hw.mem_eq H.reprA.1 (fun hb => H.reprA.2 _ ⟨sc, hc, x, n, hk, hb⟩ rfl)]
      exact H.rest.repr)
    (by
      show σ.schedulerAction = _
      rw [nK _ H.sch.cpuCs layout.node.SCHED_ACTION (by simp [layout.node.SCHED_ACTION])
        (by simp [layout.node.SCHED_ACTION]) (by rw [hr56]; simp [layout.node.SCHED_ACTION])]
      exact H.sch.act)
    H.actOn hrd hinv hcore (fun p hp => H.rest.rq p hp) H.rest.rqDom rfl
    ⟨fun d p u hu => let ⟨w, h1, h2⟩ := H.run.1 d p u hu; ⟨w, hkt _ w h1, h2⟩,
      fun u hu => let ⟨w, h1, h2⟩ := H.run.2 u hu; ⟨w, hkt _ w h1, h2⟩⟩
    (fun c' hc' => by
      by_cases e : c' = sc
      · rw [e]; exact hcc
      obtain ⟨y', k, hky, hy⟩ := H.scr.sc c' hc'
      have h16 := hy.hdr (K := 16#u64) (by simp) (by simp)
      have hcE : scCoreA c' = scWA c' 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      refine hw.mem_eq (H.scCoreFoot hc').1 (fun ho => ?_)
      rw [hcE] at ho; exact H.scp.disj c' hc' sc hc e y' k x n hky hk _ (hy.in_obj h16.2) ho)

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- `updateConsumedWith_refinesA` for any relation `Rel` closed under replacing the SC object (Lift 2b: also
`SchedSRB`, `SchedSRB.scObjBA`). -/
theorem updateConsumedWith_genA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {Rel : S → Fl4SpecA64.State Unit → Prop} (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (hcl : ∀ {s' : S} {x x' : Fl4SpecA64.SchedContext} {n : Nat}, σ.kheap (scNameA m sc) = some (.schedContext x n) →
      WritesIn st s s' (ScObjA sc n) → ScRelWA st (IdleScA m sc) s' sc x' n → x'.scRefills = x.scRefills →
      x'.scRefillMax = x.scRefillMax → x'.scPeriod = x.scPeriod → x'.scTcb = x.scTcb →
      L.mem s' (scCoreA sc) = L.mem s (scCoreA sc) → Rel s' (updKSc σ (scNameA m sc) (.schedContext x' n)))
    (cap : Fl4SpecA64.Ticks) (toUs : Fl4SpecA64.Ticks → Fl4SpecA64.Word64)
    (hmax : cap = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = toUs v.bv ⦄) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ x n v,
      σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextUpdateConsumedWith (Z := Unit) cap toUs (scNameA m sc) σ =
        ({(r.1.bv, updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      r.2 = L.wr s (scWA sc 8#u64) v ∧ WritesIn st s r.2 (ScObjA sc n) ∧
      Rel r.2 (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ⦄ := by
  obtain ⟨x, n, hk, hx⟩ := H.scr.sc sc hc
  have hsp : Fl4SpecA64.schedContextUpdateConsumedWith (Z := Unit) cap toUs (scNameA m sc) σ =
      (if cap ≤ x.scConsumed then
        (do
          Fl4SpecA64.setScObjRef Fl4SpecA64.scConsumedUpdate (scNameA m sc) (x.scConsumed - cap)
          return toUs cap) σ
      else (do
          Fl4SpecA64.setScObjRef Fl4SpecA64.scConsumedUpdate (scNameA m sc) 0
          return toUs x.scConsumed) σ) := by
    unfold Fl4SpecA64.schedContextUpdateConsumedWith
    rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_pure_bindSc]
    split_ifs <;> rfl
  have fin : ∀ (v : U64) (w : Fl4SpecA64.Ticks), v.bv = w → ∀ (r : U64) (tm : Fl4SpecA64.Ticks), r.bv = tm →
      (Fl4SpecA64.setScObjRef Fl4SpecA64.scConsumedUpdate (scNameA m sc) w >>= fun _ => pure tm) σ =
        ({(r.bv, updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      WritesIn st s (L.wr s (scWA sc 8#u64) v) (ScObjA sc n) ∧
      Rel (L.wr s (scWA sc 8#u64) v)
        (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) := by
    intro v w hv r tm hr
    obtain ⟨hx', hw⟩ := hx.set_consumed v
    have h8 := hx.hdr (K := 8#u64) (by simp) (by simp)
    have h16 := hx.hdr (K := 16#u64) (by simp) (by simp)
    obtain ⟨-, -, hfit⟩ := hx.bounds
    have hcc : L.mem (L.wr s (scWA sc 8#u64) v) (scCoreA sc) = L.mem s (scCoreA sc) := by
      have hcE : scCoreA sc = scWA sc 16#u64 := by unfold scCoreA scWA layout.sc.CORE; rfl
      rw [hcE]
      refine L.mem_wr_ne h8.1 h16.1 ?_
      rw [scWA_val (sc := sc) (K := 8#u64) (by simp; omega), scWA_val (sc := sc) (K := 16#u64) (by simp; omega)]
      simp
    refine ⟨?_, hw, hcl hk hw hx' rfl rfl rfl rfl hcc⟩
    show (Fl4SpecA64.updateSchedContext (scNameA m sc) _ >>= _) σ = _
    rw [nd_bind_oneSc (updateSchedContext_eqA hk _), hr, hv]; rfl
  unfold schedcontext.update_consumed
  refine WP.spec_bind (obj.Sc.consumed.specSc s sc) ?_
  rintro cv rfl
  have hxc : x.scConsumed = (L.mem s (scWA sc 8#u64)).bv := hx.consumed
  by_cases hge : L.mem s (scWA sc 8#u64) ≥ core.num.U64.MAX
  · simp only [hge, ↓reduceIte]
    have hmv : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
    have hcm : L.mem s (scWA sc 8#u64) = core.num.U64.MAX := by
      have := (L.mem s (scWA sc 8#u64)).hBounds
      scalar_tac
    rw [hcm] at hxc ⊢
    step as ⟨i, hi⟩
    have hi0 : i = 0#u64 := by scalar_tac
    subst hi0
    refine WP.spec_bind (obj.Sc.set_consumed.specSc s sc _) ?_
    rintro s1 rfl
    refine WP.spec_bind (htu _) ?_
    intro r hr
    rw [WP.spec_ok]
    obtain ⟨h1, h2, h3⟩ := fin 0#u64 (x.scConsumed - cap)
      (by rw [hxc, hmax, BitVec.sub_self]; rfl) r _ (by rw [hr, ← hmax])
    refine ⟨x, n, 0#u64, hk, ?_, rfl, h2, h3⟩
    rw [hsp, if_pos (by rw [hxc, hmax]; exact BitVec.le_refl _)]
    exact h1
  · simp only [hge, ↓reduceIte]
    refine WP.spec_bind (obj.Sc.set_consumed.specSc s sc _) ?_
    rintro s1 rfl
    refine WP.spec_bind (htu _) ?_
    intro r hr
    rw [WP.spec_ok]
    obtain ⟨h1, h2, h3⟩ := fin 0#u64 0 rfl r _ (by rw [hr, ← hxc])
    refine ⟨x, n, 0#u64, hk, ?_, rfl, h2, h3⟩
    rw [hsp, if_neg (by rw [hxc, hmax, ← u64_le_bvSc]; exact hge)]
    exact h1

/-- The SC update is independent of the tick conversion supplied by the platform. -/
theorem updateConsumedWith_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (cap : Fl4SpecA64.Ticks) (toUs : Fl4SpecA64.Ticks → Fl4SpecA64.Word64)
    (hmax : cap = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = toUs v.bv ⦄) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ x n v,
      σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextUpdateConsumedWith (Z := Unit) cap toUs (scNameA m sc) σ =
        ({(r.1.bv, updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      r.2 = L.wr s (scWA sc 8#u64) v ∧ WritesIn st s r.2 (ScObjA sc n) ∧
      SchedSRA st Z m κ r.2 (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ⦄ :=
  updateConsumedWith_genA H.toSchedSRN a hc (fun hk hw hx' e1 e2 e3 e4 hcc => H.scObjA hc hk hw hx' e1 e2 e3 e4 hcc)
    cap toUs hmax htu

/-- **`update_consumed` refines `sched_context_update_consumed`** (module docstring). -/
theorem update_consumed_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (hmax : Fl4SpecA64.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.ticksToUs v.bv ⦄) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ x n v,
      σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextUpdateConsumed (Z := Unit) (scNameA m sc) σ =
        ({(r.1.bv, updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      r.2 = L.wr s (scWA sc 8#u64) v ∧ WritesIn st s r.2 (ScObjA sc n) ∧
      SchedSRA st Z m κ r.2 (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ⦄ := by
  simpa only [Fl4SpecA64.schedContextUpdateConsumedWith_eq_l4v] using
    updateConsumedWith_refinesA H a hc Fl4SpecA64.maxTicksToUs Fl4SpecA64.ticksToUs hmax htu

/-- [P] AArch64 `Arch.ticks_to_us` returns the FL4 conversion of its input. -/
def Fl4TicksToUsAgreeA (ar : machine.Arch A) (a : A) : Prop :=
  ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.fl4TicksToUs v.bv ⦄

/-- Concrete consumed-time read/reset against the FL4 timer and cap. -/
theorem fl4_update_consumed_refinesA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {sc : U64} (hc : sc ∈ Z.C)
    (htu : Fl4TicksToUsAgreeA ar a) :
    schedcontext.update_consumed st ar s a sc ⦃ r => ∃ x n v,
      σ.kheap (scNameA m sc) = some (.schedContext x n) ∧
      Fl4SpecA64.fl4SchedContextUpdateConsumed (Z := Unit) (scNameA m sc) σ =
        ({(r.1.bv, updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      r.2 = L.wr s (scWA sc 8#u64) v ∧ WritesIn st s r.2 (ScObjA sc n) ∧
      SchedSRA st Z m κ r.2 (updKSc σ (scNameA m sc) (.schedContext { x with scConsumed := v.bv } n)) ⦄ := by
  have hcap : Fl4SpecA64.fl4MaxConsumedTicks = core.num.U64.MAX.bv := rfl
  exact updateConsumedWith_refinesA H a hc _ _ hcap htu

/-- **`update_consumed` of a TCB's SC** (module docstring; ruling item 1's statement). -/
theorem update_consumed_tcbA {Z : XSetsA} {m : Fl4SpecA64.McState} {κ : U64 → U64} {s : S}
    {σ : Fl4SpecA64.State Unit} (H : SchedSRA st Z m κ s σ) (a : A) {t : U64} (ht : t ∈ Z.T)
    (h0 : L.mem s (scA t) ≠ 0#u64)
    (hmax : Fl4SpecA64.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, ar.ticks_to_us a v ⦃ r => r.bv = Fl4SpecA64.ticksToUs v.bv ⦄) :
    (∃ x, σ.kheap (specPtr t) = some (.tcb x) ∧ x.tcbSchedContext = some (scNameA m (L.mem s (scA t)))) ∧
    schedcontext.update_consumed st ar s a (L.mem s (scA t)) ⦃ r => ∃ x n v,
      σ.kheap (scNameA m (L.mem s (scA t))) = some (.schedContext x n) ∧
      Fl4SpecA64.schedContextUpdateConsumed (Z := Unit) (scNameA m (L.mem s (scA t))) σ =
        ({(r.1.bv, updKSc σ (scNameA m (L.mem s (scA t))) (.schedContext { x with scConsumed := v.bv } n))}, False) ∧
      r.2 = L.wr s (scWA (L.mem s (scA t)) 8#u64) v ∧ WritesIn st s r.2 (ScObjA (L.mem s (scA t)) n) ∧
      SchedSRA st Z m κ r.2
        (updKSc σ (scNameA m (L.mem s (scA t))) (.schedContext { x with scConsumed := v.bv } n)) ⦄ := by
  obtain ⟨x, hkt, hsct⟩ := H.sch.tcb t ht
  refine ⟨⟨x, hkt, by rw [hsct]; unfold optScA; rw [if_neg h0]; rfl⟩, ?_⟩
  exact update_consumed_refinesA H a (H.rest.scMem t ht h0) hmax htu

end

end

end Fl4ProofsA64.P3.Sched
