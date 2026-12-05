/-
P3 (AArch64, delete hooks, contract §89): **`SchedValidA` across the SchedContext finaliser** and its hook at
`DelWTopA` / `DelWxTopA`.

* **`scFin_schedValid`**: `unbind_all_tcbs` leaves no TCB bound to the SC (`ScInvA.back`), the three unlinks keep that,
  and making an SC no TCB is bound to inactive keeps `SchedValidA`.
* **`finHookScSvA`**: `finHookScA` through `FinHookKA.timeA` and `FinHookKA.topA`.

No named premise of its own (`finHookScA`'s: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`). New module.
-/
import Fl4ProofsA64.P3.Stage3DelSvReplyA
import Fl4ProofsA64.P3.Stage3DelSvSuspendA
import Fl4ProofsA64.P3.DelScHookA
import Fl4ProofsA64.P3.DelThrTimeA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

/-- No TCB is bound to the SC at `p`. -/
def NoBoundA (p : ObjRef) (σ : State Unit) : Prop :=
  ∀ t x, σ.kheap t = some (.tcb x) → x.tcbSchedContext ≠ some p

theorem NoBoundA.ofTKeep {p : ObjRef} {σ σ' : State Unit} (h : NoBoundA p σ) (k : TKeepA σ σ') : NoBoundA p σ' := by
  obtain ⟨-, -, -, -, -, kb, -, -, -⟩ := k
  intro t x' hx'
  obtain ⟨x, hx, e, -⟩ := kb t x' hx'
  rw [e]
  exact h t x hx

/-- An SC no TCB is bound to may be replaced by any SC. -/
theorem SchedValidA.updUnbound {σ : State Unit} {p : ObjRef} {y y' : SchedContext} {k : Nat} (h : SchedValidA σ)
    (hnb : NoBoundA p σ) (hk : σ.kheap p = some (.schedContext y k)) :
    SchedValidA { σ with kheap := Function.update σ.kheap p (some (.schedContext y' k)) } ∧
      NoBoundA p { σ with kheap := Function.update σ.kheap p (some (.schedContext y' k)) } := by
  have fwd : ∀ t x, σ.kheap t = some (.tcb x) →
      Function.update σ.kheap p (some (.schedContext y' k)) t = some (.tcb x) := by
    intro t x e
    have ne : t ≠ p := fun c => by rw [c, hk] at e; cases e
    rw [Function.update_of_ne ne]; exact e
  have back : ∀ t x, Function.update σ.kheap p (some (.schedContext y' k)) t = some (.tcb x) →
      σ.kheap t = some (.tcb x) := by
    intro t x e
    by_cases c : t = p
    · rw [c, Function.update_self] at e; cases e
    · rwa [Function.update_of_ne c] at e
  have act : ∀ t x q, σ.kheap t = some (.tcb x) → x.tcbSchedContext = some q → ScActiveAtA σ q →
      ScActiveAtA { σ with kheap := Function.update σ.kheap p (some (.schedContext y' k)) } q := by
    rintro t x q e es ⟨z, j, hz, ha⟩
    have ne : q ≠ p := fun c => hnb t x e (c ▸ es)
    exact ⟨z, j, by show Function.update σ.kheap p _ q = _; rw [Function.update_of_ne ne]; exact hz, ha⟩
  refine ⟨⟨fun d pr t hm => ?_, fun e1 e2 => ?_, fun t x q e1 e2 e3 => ?_, fun t ht => ?_⟩,
    fun t x e => hnb t x (back t x e)⟩
  · obtain ⟨⟨x, q, e, es, a⟩, nr⟩ := h.rq d pr t hm
    exact ⟨⟨x, q, fwd _ _ e, es, act _ _ _ e es a⟩, nr⟩
  · obtain ⟨⟨x, q, e, es, a⟩, nr⟩ := h.act e1 e2
    exact ⟨⟨x, q, fwd _ _ e, es, act _ _ _ e es a⟩, nr⟩
  · have e := back _ _ e1
    exact act _ _ _ e e3 (h.blk t x q e e2 e3)
  · obtain ⟨x, q, e, es, a⟩ := h.rls t ht
    exact ⟨x, q, fwd _ _ e, es, act _ _ _ e es a⟩

theorem setInactive_unbound (p : ObjRef) :
    HT (fun σ => SchedValidA σ ∧ NoBoundA p σ) (schedContextSetInactive (Z := Unit) p)
      (fun _ σ => SchedValidA σ) := by
  have step : ∀ f : SchedContext → SchedContext,
      HT (fun σ => SchedValidA σ ∧ NoBoundA p σ) (updateSchedContext (Z := Unit) p f)
        (fun _ σ => SchedValidA σ ∧ NoBoundA p σ) := by
    intro f σ h r hr
    obtain ⟨y, k, hk, e⟩ := updateSchedContext_memA p f hr
    rw [e]
    exact h.1.updUnbound h.2 hk
  unfold schedContextSetInactive
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ) (step _) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ) (step _) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ) (step _) fun _ => ?_
  exact HT.mono (step _) (fun _ h => h) (fun _ _ h => h.1)

/-- `sched_context_unbind_tcb` leaves no TCB bound to the SC, given the SC / TCB back-pointers. -/
theorem unbindTcb_noBoundA {σ : State Unit} {p t : ObjRef} {x : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k)) (ht : x.scTcb = some t)
    (back : ∀ u xu, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p → x.scTcb = some u)
    {r : Unit × State Unit} (hr : r ∈ (schedContextUnbindTcb (Z := Unit) p σ).1) : NoBoundA p r.2 := by
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A : a.2.kheap = σ.kheap := by
    unfold Fl4Spec.NonDet.when at ha
    split_ifs at ha
    · have e := (rescheduleRequired_memA ha).1.1
      rw [e]
    · have : a = ((), σ) := ha
      rw [this]
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have B : b.2.kheap = σ.kheap := (tcbSchedDeq_kheapA t hb).trans A
  obtain ⟨c, hc', hr⟩ := mem_bindA.1 hr
  have C : c.2.kheap = σ.kheap := (tcbReleaseRemove_kheapA t hc').trans B
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  unfold setTcbObjRef at hd
  obtain ⟨zt, hzt, ez⟩ := threadSet_memA _ _ hd
  unfold setScObjRef at hr
  obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hr
  intro u xu hu
  rw [ey] at hu
  change Function.update d.2.kheap p _ u = _ at hu
  have ne : u ≠ p := fun e => by rw [e, Function.update_self] at hu; cases hu
  rw [Function.update_of_ne ne, ez] at hu
  change Function.update c.2.kheap t _ u = _ at hu
  by_cases e : u = t
  · rw [e, Function.update_self] at hu
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hu)
    intro h
    cases h
  · rw [Function.update_of_ne e, C] at hu
    intro h
    have := back u xu hu h
    rw [ht] at this
    exact e (Option.some.inj this).symm

theorem unbindAll_unbound (p : ObjRef) (hni : p ≠ idleScPtr) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ ∧
        ∀ u xu, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p →
          ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some u)
      (schedContextUnbindAllTcbs (Z := Unit) p) (fun _ σ => SchedValidA σ ∧ NoBoundA p σ) := by
  rintro σ ⟨sv, rq, back⟩ r hr
  unfold schedContextUnbindAllTcbs at hr
  obtain ⟨g, hg, hr⟩ := mem_bindA.1 hr
  have hg0 := hg
  unfold getSchedContext at hg0
  obtain ⟨o, ho, hg1⟩ := mem_bindA.1 hg0
  obtain ⟨e2, hk0⟩ := getObject_mem ho
  obtain ⟨y, k, hk⟩ : ∃ y k, σ.kheap p = some (.schedContext y k) := by
    rw [hk0]
    generalize o.1 = ob at hg1
    cases ob with
    | schedContext y k => exact ⟨y, k, rfl⟩
    | _ => exact absurd hg1 (Set.notMem_empty _)
  rw [Sched.getSchedContext_eqA hk] at hg
  obtain rfl : g = (y, σ) := hg
  dsimp only at hr
  have back' : ∀ u xu, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p → y.scTcb = some u := by
    intro u xu hu hp
    obtain ⟨y', k', hk', e⟩ := back u xu hu hp
    rw [hk] at hk'; cases hk'
    exact e
  unfold Fl4Spec.NonDet.when at hr
  split_ifs at hr with hc
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hc.1
    exact ⟨(schedContextUnbindTcb_fia p σ ⟨FIA.ofValid sv, rq⟩ r hr).toValid,
      unbindTcb_noBoundA hk ht back' hr⟩
  · have er : r = ((), σ) := hr
    rw [er]
    refine ⟨sv, fun u xu hu hp => ?_⟩
    exact hc ⟨by rw [back' u xu hu hp]; simp, hni⟩

/-- A `TKeepA` step keeps `SchedValidA` and the absence of bound TCBs. -/
theorem HT.unbound_tp (p : ObjRef) {α : Type} {m : SMonad Unit α} (h : TPres m) :
    HT (fun σ => SchedValidA σ ∧ NoBoundA p σ) m (fun _ σ => SchedValidA σ ∧ NoBoundA p σ) :=
  fun σ hσ r hr =>
    ⟨((FIA.ofValid hσ.1).ofTKeep (h σ r hr)).toValid, hσ.2.ofTKeep (h σ r hr)⟩

/-- (integration round 2) `sched_context_set_inactive` keeps `TmA`: the refill list is emptied together with
`refill_max := 0`, so the SC ends inactive (`CurKeepA.sc` is vacuous at it). -/
theorem schedContextSetInactive_tmA (p : ObjRef) : NdTmA (schedContextSetInactive (Z := Unit) p) := fun σ r hr => by
  unfold schedContextSetInactive at hr
  obtain ⟨u1, h1, hr⟩ := mem_bindA.1 hr
  obtain ⟨u2, h2, hr⟩ := mem_bindA.1 hr
  obtain ⟨y, n, hy, e1⟩ := updateSchedContext_memA p _ h1
  obtain ⟨y2, n2, hy2, e2⟩ := updateSchedContext_memA p _ h2
  rw [e1] at hy2
  simp only [Function.update_self, Option.some.injEq, KernelObject.schedContext.injEq] at hy2
  obtain ⟨rfl, rfl⟩ := hy2
  have T12 : TmA σ u2.2 := by
    have e : u2.2 = { σ with kheap := Function.update σ.kheap p (some (.schedContext
        (scRefillMaxUpdate (fun _ => 0) (scRefillsUpdate (fun _ => []) y)) n)) } := by
      rw [e2, e1]; simp [Function.update_idem]
    rw [e]
    exact scW_tmA hy (fun h => by simp [scActive, activeSc, scRefillMaxUpdate] at h)
  have T34 : NdTmA (do
      updateSchedContext (Z := Unit) p (scBudgetUpdate fun _ => 0)
      updateSchedContext (Z := Unit) p (scSporadicUpdate fun _ => false)) :=
    NdTmA.bind (updateSchedContext_tmA _ _ fun _ h => ⟨h, rfl⟩) fun _ =>
      updateSchedContext_tmA _ _ fun _ h => ⟨h, rfl⟩
  exact tmA_trans T12 (T34 u2.2 r hr)

/-- **The SchedContext finaliser's spec side keeps `SchedValidA`** (module docstring). -/
theorem scFin_schedValid (p : ObjRef) (hni : p ≠ idleScPtr) (c : Word) (f : Bool) :
    HT (fun σ => SchedValidA σ ∧ RqDomPrio σ ∧
        ∀ u xu, σ.kheap u = some (.tcb xu) → xu.tcbSchedContext = some p →
          ∃ y k, σ.kheap p = some (.schedContext y k) ∧ y.scTcb = some u)
      (do Fl4Spec.NonDet.when (f = true) (schedContextUnbindAllTcbs (Z := Unit) p)
          Fl4Spec.NonDet.when (f = true) (schedContextUnbindNtfn p)
          Fl4Spec.NonDet.when (f = true) (schedContextUnbindReply p)
          Fl4Spec.NonDet.when (f = true) (schedContextUnbindYieldFrom p)
          Fl4Spec.NonDet.when (f = true) (schedContextSetInactive p))
      (fun _ σ => SchedValidA σ) := by
  cases f
  · refine HT.bind (Q := fun _ σ => SchedValidA σ) (HT.when (fun h => by cases h) (fun _ _ h => h.1)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => SchedValidA σ) (HT.when (fun h => by cases h) (fun _ _ h => h)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => SchedValidA σ) (HT.when (fun h => by cases h) (fun _ _ h => h)) fun _ => ?_
    refine HT.bind (Q := fun _ σ => SchedValidA σ) (HT.when (fun h => by cases h) (fun _ _ h => h)) fun _ => ?_
    exact HT.when (fun h => by cases h) (fun _ _ h => h)
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ)
    (HT.when (fun _ => unbindAll_unbound p hni) (fun h => absurd rfl h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ)
    (HT.when (fun _ => HT.unbound_tp p (by
      unfold schedContextUnbindNtfn doUnbindNtfnSc NonDet.maybeM; tpres)) (fun h => absurd rfl h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ)
    (HT.when (fun _ => HT.unbound_tp p (by unfold schedContextUnbindReply; tpres))
      (fun h => absurd rfl h)) fun _ => ?_
  refine HT.bind (Q := fun _ σ => SchedValidA σ ∧ NoBoundA p σ)
    (HT.when (fun _ => HT.unbound_tp p (by
      unfold schedContextUnbindYieldFrom completeYieldTo setConsumed schedContextUpdateConsumed
        schedContextCancelYieldTo NonDet.maybeM
      tpres)) (fun h => absurd rfl h)) fun _ => ?_
  exact HT.when (fun _ => setInactive_unbound p) (fun h => absurd rfl h)

section
variable {m : Fl4SpecA64.McState}
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Pp Tb : Set U64} {Lv : U64 → Nat} {ia ie : Nat}
  {N E Rp : Set U64} {κ : U64 → U64} {n : Nat} {ipa : U64} {Clock : A → MachineState → Prop} {s0 : S}

/-- **The SchedContext hook at `DelWTopA`**. -/
theorem finHookScSvA (Da : DelArchA st ar AR Clock) (s0 : S)
    (Rv : S → A → State Unit → MdbGhostA → U64 → Prop)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    (h1 : fl4A64Platform.numNodes = 1) :
    FinHookKA st .schedContext ar Z.th OS fl4FinaliseCap
      (DelWTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m ar ipa Clock s0)
      (DelWxTopGA st Ag AR Z H OS U Pp Tb Lv ia ie N E Rp κ n m Clock s0) (DelRdXA st ar Z H OS ipa Rv) (DelRzA st) := by
  have cap : ∀ (c : capability.Cap) (ac : Cap), finKindA c = some .schedContext → CapEqA c ac →
      ∃ p b, c = .SchedContext p b ∧ ac = absCapA c := by
    intro c ac hk hac
    cases c <;> simp [finKindA] at hk
    exact ⟨_, _, rfl, hac.symm⟩
  have H0 := finHookScA (st := st) (Ag := Ag) (ar := ar) (AR := AR) (Z := Z) (H := H) (OS := OS) (U := U) (Pp := Pp)
    (Tb := Tb) (Lv := Lv) (ia := ia) (ie := ie) (N := N) (E := E) (Rp := Rp) (κ := κ) (n := n) (m := m) (ipa := ipa)
    s0 Rv hA hCs hmax htu h1
  refine FinHookKA.topA (FinHookKA.timeA H0 ?_ Da.clockFr ?_) ?_
  · intro c ac d σ x σ' hck hac hmem
    obtain ⟨p, b, rfl, rfl⟩ := cap c ac hck hac
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    have t : NdTmA (finaliseCap (Z := Unit) (absCapA (.SchedContext p b)) d) := by
      simp only [absCapA]
      unfold finaliseCap schedContextUnbindAllTcbs schedContextUnbindNtfn schedContextUnbindReply
        schedContextUnbindYieldFrom doUnbindNtfnSc NonDet.unless NonDet.liftM
      tm
      all_goals first
        | exact schedContextSetInactive_tmA _
        | exact setMrs_tmA _ _ _
        | ((try simp only [getScObjRef, getSkObjRef]); tm)
    simp only [absCapA] at t
    exact t σ (x, σ') hmem
  · intro s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
    exact FinHookKA.clockOfA (C := fun a => Clock a σ.machineState) (finHookScA (m := m) (ipa := ipa) s0 Rv hA hCs hmax htu h1) s a σ G sl c ac f D hW hsl hc hk hg hac hf hCl
  · intro s a σ G sl c ac D hW hsl hc hk hac d x σ' hd hmem
    obtain ⟨p, b, rfl, rfl⟩ := cap c ac hk hac
    obtain ⟨⟨-, ⟨⟨Q, R, hw, Ac, Bf, stack, J, -⟩, -⟩, sv⟩, -⟩ := hW
    have hOSx : cslotAddrA sl ∈ OS := D.mem_slot hsl
    have hH : H p = some (.sc b.val) := (J.capTy _ hOSx).2.2.2.1 p b hc
    have hni := J.ciSc _ hOSx p b hc
    have hp : p ∈ Z.C := by
      rw [← J.scs]
      first
        | exact ⟨_, hH⟩
        | (change H p ∈ _; rw [hH]; simp)
        | simp [Heap.scs, hH]
    have hni' : specPtr p ≠ idleScPtr := J.sr.sch.scOff p hp hni
    simp only [absCapA] at hmem
    rw [fl4FinaliseCap_plainA (by intro h; exact h)] at hmem
    unfold finaliseCap at hmem
    dsimp only at hmem
    obtain ⟨y1, hy1, hr⟩ := mem_bindA.1 hmem
    obtain ⟨y2, hy2, hr⟩ := mem_bindA.1 hr
    obtain ⟨y3, hy3, hr⟩ := mem_bindA.1 hr
    obtain ⟨y4, hy4, hr⟩ := mem_bindA.1 hr
    obtain ⟨y5, hy5, hr⟩ := mem_bindA.1 hr
    have er : σ' = y5.2 := congrArg Prod.snd (show (x, σ') = (_, y5.2) from hr)
    rw [er]
    exact scFin_schedValid (specPtr p) hni' 0 d σ ⟨sv, rqDomPrio_of_schedA J.sr, fun u xu hu hp => J.sr.inv.back u xu _ hu hp⟩ y5
      (mem_bindA.2 ⟨y1, hy1, mem_bindA.2 ⟨y2, hy2, mem_bindA.2 ⟨y3, hy3, mem_bindA.2 ⟨y4, hy4, hy5⟩⟩⟩⟩)

end

end

end Fl4ProofsA64.P3
