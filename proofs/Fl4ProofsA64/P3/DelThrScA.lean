/-
P3 (AArch64, delete hooks W3, contract §77): **the Thread finaliser's SC unbinding at the record** (slice 2, step 2).
After `timer.remove`, `finalise_cap_object (.Thread t) true` reads `t`'s SC word. If it is nonzero, the program
runs `schedcontext.unbind_tcb`, reads the SC's yielder, and runs `complete_yield_to` when there is one. This refines
l4v's `unbind_from_sc t` (`schedContextUnbindTcb` of the bound SC, then `complete_yield_to` of its yielder), and
`JStage3TA` holds again.

* `unbindTcb_stepA` / `unbindTcb_repA`: `sched_context_unbind_tcb` keeps the loop invariant and every SC's reply list
  (the bodies of `unbindAllTcbs_stepA` / `unbindAllTcbs_repA` without the outer `when`).
* `unbindFromSc_memA`: the spec outcome of `unbind_from_sc` from its two steps.
* `JStage3TA.thrSc_recA`: the record after the fragment. The end state is an `ScEndGA` with no notification and no
  reply touched, and `DelScRecA`'s `JStage3TA.rec_scEndA` rebuilds the record.

Premises: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`. Caller hypotheses: `hti` (`t` is not the idle thread, from
`JStage3TA.notIdle_of_capA`) and `hQ7` (J7 does not read the ghost queues).
-/
import Fl4ProofsA64.P3.DelScRecA
import Fl4ProofsA64.P3.DelThrTimerA
import Fl4ProofsA64.P3.ScUnbAllA
import Fl4ProofsA64.P1.QueueFinal
import Fl4ProofsA64.P1.QueueFinSc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

/-- **`sched_context_unbind_tcb`** of an SC other than `idle_sc_ptr` (`unbindAllTcbs_stepA`'s body). -/
theorem unbindTcb_stepA {σ : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n) {p t : ObjRef}
    {x : SchedContext} {k : Nat} (hk : σ.kheap p = some (.schedContext x k)) (hp : p ≠ idleScPtr)
    (ht : x.scTcb = some t) {r : Unit × State Unit} (hr : r ∈ (schedContextUnbindTcb (Z := Unit) p σ).1) :
    RStepA m n σ r.2 := by
  have hti : t ≠ σ.idleThread := h.boundNotIdle hk hp ht
  unfold schedContextUnbindTcb at hr
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk), ht,
    nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
    nd_gets_bindSc] at hr
  obtain ⟨a, ha, hr⟩ := mem_bindA.1 hr
  have A : RStepA m n σ a.2 := by
    unfold Fl4Spec.NonDet.when at ha
    split_ifs at ha
    · exact RStepA.of_queue (h.reschedule ha) (rescheduleRequired_memA ha).1 (rescheduleRequired_memA ha).2
    · have : a = ((), σ) := ha
      rw [this]
      exact RStepA.refl h
  obtain ⟨b, hb, hr⟩ := mem_bindA.1 hr
  have B := A.trans (tcbSchedDeq_stepA t A.inv hb)
  obtain ⟨c, hc', hr⟩ := mem_bindA.1 hr
  have C := B.trans (tcbReleaseRemove_stepA t B.inv hc')
  obtain ⟨d, hd, hr⟩ := mem_bindA.1 hr
  have D : RStepA m n σ d.2 := by
    unfold setTcbObjRef at hd
    obtain ⟨z, hz, ez⟩ := threadSet_memA _ _ hd
    rw [ez]
    exact C.trans (RStepA.tcbSc C.inv hz (by rw [C.idle]; exact hti) none (fun h0 => by cases h0))
  unfold setScObjRef at hr
  obtain ⟨y, j, hy, ey⟩ := updateSchedContext_memA _ _ hr
  rw [ey]
  exact D.trans (RStepA.updSc D.inv hy hp rfl rfl rfl (Or.inr (fun h => by cases h)))

/-- `sched_context_unbind_tcb` keeps every SC's reply list (`unbindAllTcbs_repA`'s body). -/
theorem unbindTcb_repA {σ : State Unit} {p t : ObjRef} {x : SchedContext} {k : Nat}
    (hk : σ.kheap p = some (.schedContext x k)) (ht : x.scTcb = some t) {r : Unit × State Unit}
    (hr : r ∈ (schedContextUnbindTcb (Z := Unit) p σ).1) :
    ∀ q y n, σ.kheap q = some (.schedContext y n) →
      ∃ y', r.2.kheap q = some (.schedContext y' n) ∧ y'.scReplies = y.scReplies := by
  intro q z n hq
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
  have D : d.2.kheap q = some (.schedContext z n) := by
    have ne : q ≠ t := fun e => by rw [e, ← C, hzt] at hq; cases hq
    rw [ez]
    change Function.update c.2.kheap t _ q = _
    rw [Function.update_of_ne ne, C]; exact hq
  rw [ey]
  by_cases e : q = p
  · subst e
    rw [D] at hy; cases hy
    exact ⟨scTcbUpdate (fun _ => none) z, by change Function.update d.2.kheap q _ q = _; rw [Function.update_self], rfl⟩
  · exact ⟨z, by change Function.update d.2.kheap p _ q = _; rw [Function.update_of_ne e]; exact D, rfl⟩

/-- `unbind_from_sc t` from its two steps, for a thread bound to `P`. -/
theorem unbindFromSc_memA {σ σ1 σ' : State Unit} {t P : ObjRef} {x : Tcb} {y : SchedContext} {k : Nat}
    (hx : σ.kheap t = some (.tcb x)) (hs : x.tcbSchedContext = some P)
    (h1 : ((), σ1) ∈ (schedContextUnbindTcb (Z := Unit) P σ).1)
    (hk : σ1.kheap P = some (.schedContext y k))
    (h2 : ((), σ') ∈ (NonDet.maybeM (completeYieldTo (Z := Unit)) y.scYieldFrom σ1).1) :
    ((), σ') ∈ (unbindFromSc (Z := Unit) t σ).1 := by
  have e1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext t σ = ({(some P, σ)}, False) := by
    unfold getTcbObjRef
    rw [threadGet_eqA _ hx, hs]
  unfold unbindFromSc
  rw [nd_bind_oneSc e1]
  refine mem_bindA.2 ⟨((), σ1), h1, ?_⟩
  show ((), σ') ∈ ((getSchedContext (Z := Unit) P >>= fun sc =>
    NonDet.maybeM (completeYieldTo (Z := Unit)) sc.scYieldFrom) σ1).1
  rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk)]
  exact h2

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 3200000 in
/-- **The Thread finaliser's SC unbinding at the record** (module docstring). -/
theorem JStage3TA.thrSc_recA {ar : machine.Arch A} [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hQ7 : ∀ Q Rl, J7 { Z with Q := Q, R := Rl } = J7 Z)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) (hti : specPtr t ≠ σ.idleThread) :
    (do
      let i ← obj.Tcb.sc st t s
      let b ← obj.Sc.is_null i
      if b then ok (s, a) else do
        let s6 ← schedcontext.unbind_tcb st s i
        let i1 ← obj.Sc.yield_from st i s6
        let b1 ← obj.Tcb.is_null i1
        if b1 then ok (s6, a) else schedcontext.complete_yield_to st ar s6 a i1) ⦃ r =>
      r.2 = a ∧ ∃ (σ' : Fl4SpecA64.State Unit) (Q : U64 → U64 → List U64) (R : U64 → List U64) (Ac' : Set U64)
        (yf : U64) (d : Fl4SpecA64.Data),
        ((), σ') ∈ (unbindFromSc (Z := Unit) (specPtr t) σ).1 ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7
          r.1 a σ' m ∧
        WritesIn st s r.1 (SchedStepNWA (st := st) N E Rp Z m σ s) ∧ OSKeep st OS s r.1 ∧ SchedFrameA σ σ' ∧
        σ'.idleThread = σ.idleThread ∧ ScEndGA st Z N Rp m s r.1 σ σ' 0#u64 0#u64 yf d ∧
        (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
          (K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 ∧ K.val ≠ 3464 ∧ K.val ≠ 3472 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧
            K.val ≠ 3592) → L.mem r.1 (wa u K) = L.mem s (wa u K)) ⦄ := by
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have L0 : LoopInvA σ m n := ⟨J.sinv, J.sidle, J.sact⟩
  have hst : StEqA Z.T (L.mem s) σ := by
    intro u hu x hxt
    obtain ⟨y, hy, rel⟩ := J.ep.tcb u hu
    rw [hxt] at hy; cases hy
    rw [← Notif.tsCode_eqA]; exact rel.st
  obtain ⟨x, hx, hxs⟩ := J.sr.sch.tcb t ht
  refine WP.spec_bind (obj.Tcb.sc.spec s t) ?_
  rintro c rfl
  refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
  rintro b rfl
  by_cases h0 : L.mem s (scA t) = 0#u64
  · -- no SC: nothing happens
    rw [if_pos (by simpa using h0), WP.spec_ok]
    have hn : x.tcbSchedContext = none := by rw [hxs, h0]; unfold optScA; rw [if_pos rfl]
    have e1 : getTcbObjRef (Z := Unit) Tcb.tcbSchedContext (specPtr t) σ = ({(none, σ)}, False) := by
      unfold getTcbObjRef
      rw [threadGet_eqA _ hx, hn]
    have sp : ((), σ) ∈ (unbindFromSc (Z := Unit) (specPtr t) σ).1 := by
      unfold unbindFromSc
      rw [nd_bind_oneSc e1]
      exact mem_bindA.2 ⟨((), σ), rfl, rfl⟩
    refine ⟨rfl, σ, Z.Q, Z.R, Ac, 0#u64, 0, sp, J, WritesIn.refl _ _, OSKeep.reflA _,
      ⟨SpecSchedA.refl _, SSzA.refl _, rfl⟩, rfl, ?_, fun _ _ _ _ _ _ => rfl⟩
    exact ⟨WritesIn.refl _ _, fun c => absurd rfl c, fun c => absurd rfl c, fun c => absurd rfl c,
      fun r x hx => ⟨x, x.tcbSchedContext, hx, fun c => absurd rfl c.1, fun _ => rfl⟩, fun _ _ h => h,
      fun r x hx => ⟨x.ntfnSc, hx, fun c => absurd rfl c.1, fun _ => rfl⟩,
      fun r x hx => ⟨x.replySc, hx, fun c => absurd rfl c.1, fun _ => rfl⟩, J.mcp, J.yieldRel⟩
  · -- `unbind_tcb`, then the yielder
    rw [if_neg (by simpa using h0)]
    obtain ⟨hcS, htw, -⟩ := J.blkA.2.2.1.2.2.bound t htH h0
    generalize hcdef : L.mem s (scA t) = c at h0 hcS htw hxs ⊢
    have hc : c ∈ Z.C := by rw [← J.scs]; exact hcS
    have hc0 : c ≠ 0#u64 := h0
    have hon := J.onCore_single hCs h1 ht
    obtain ⟨xs, ns, hk, hxr⟩ := J.sr.scr.sc c hc
    have ht0 := (tcb_ne01Sc (J.sr.core.tcbs t ht)).1
    have hxsT : xs.scTcb = some (specPtr t) := by
      rw [hxr.tcb, ← scTcbA_eqSc, htw, optRefS_ne ht0]
    have hni' : scNameA m c ≠ idleScPtr := by
      intro e
      obtain ⟨-, y, k, -, -, hk2, hy⟩ := J.sinv.idleSc
      rw [e] at hk
      rw [hk] at hk2
      simp only [Option.some.injEq, KernelObject.schedContext.injEq] at hk2
      obtain ⟨rfl, -⟩ := hk2
      rw [hxsT] at hy
      exact hti (Option.some.inj hy)
    have hxsc : x.tcbSchedContext = some (scNameA m c) := by
      rw [hxs]; unfold optScA; rw [if_neg h0, scNameA_eq]
    have hna : L.mem s (scTcbA c) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA c) := by
      intro _ e
      rw [htw] at e
      have h01 := tcb_ne01Sc (J.sr.core.tcbs t ht)
      refine J.noSwitch (specPtr t) ?_
      rw [J.sr.sch.act, e]
      unfold actOfA
      rw [if_neg h01.1, if_neg h01.2]
    have hidle : L.mem s (scTcbA c) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA c) := by
      intro _ e
      rw [htw] at e
      exact hti (by rw [J.sr.sch.idle, e])
    refine WP.spec_bind (WP.spec_and (sc_unbind_tcb_localA J.sr hst hc hc0 ht htw hcdef hon)
      (Fl4ProofsA64.P1.schedcontext.unbind_tcb.blk (st := st) s c J.blkA hcS hc0 hna hidle)) ?_
    rintro s1 ⟨⟨σ1, Q1, R1, sp1, H1, F1⟩, blk1, -⟩
    have m1 : ((), σ1) ∈ (schedContextUnbindTcb (Z := Unit) (scNameA m c) σ).1 := by rw [sp1]; exact rfl
    have S1 := unbindTcb_stepA L0 hk hni' hxsT m1
    have Rp1 := unbindTcb_repA hk hxsT m1
    -- the relations of the yield step at `s1`
    have words : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s1 (wa u K) = L.mem s (wa u K) :=
      fun u hu K hK h8 hne => F1.wr.mem_eq (field_aligned (J.sr.core.tcbs u hu) hK h8) (J.tcbWord_offMA hu hK hne)
    have hst1 : StEqA Z.T (L.mem s1) σ1 := by
      intro u hu z hz
      obtain ⟨z0, hz0, -⟩ := J.sr.sch.tcb u hu
      obtain ⟨y, hy, o, rfl⟩ := F1.keep.tcb _ _ hz0
      rw [hz] at hy; cases hy
      have e : stA u = wa u 3328#u64 := by rw [stA_eq]
      rw [e, words u hu 3328#u64 (by simp) (by simp) (by simp), ← e]
      exact hst u hu z0 hz0
    obtain ⟨M1, Y1⟩ := yieldFrameA (mem' := L.mem s1) (σ' := σ1) J.mcp J.yieldRel
      (fun u hu => ⟨words u hu 3440#u64 (by simp) (by simp) (by simp), words u hu 3456#u64 (by simp) (by simp) (by simp)⟩)
      (fun u hu => words u hu 3472#u64 (by simp) (by simp) (by simp))
      (fun u _ z hz => by
        obtain ⟨y, hy, o, rfl⟩ := F1.keep.tcb _ _ hz
        exact ⟨_, hy, rfl, rfl, rfl⟩)
      (fun c hc => by
        obtain ⟨z, k, hz, -⟩ := J.sr.scr.sc c hc
        obtain ⟨y, hy, e, -⟩ := S1.sc _ _ _ hz
        exact ⟨z, k, y, hz, hy, e⟩)
    obtain ⟨x1, n1, hk1, hx1⟩ := H1.scr.sc c hc
    have hyw : x1.scYieldFrom = optRefS (L.mem s1 (scYieldFromA c)) := by
      have e : scYieldFromA c = scWA c 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
      rw [e]; exact hx1.yieldFrom
    have F1' : SchedFrameA σ σ1 :=
      (inferInstance : SPresInst (schedContextUnbindTcb (Z := Unit) (scNameA m c))).pres σ ((), σ1) m1
    -- the TCB and object changes of `unbind_tcb`
    have tcb1 : ∀ r z, σ.kheap r = some (.tcb z) → ∃ o, σ1.kheap r = some (.tcb { z with tcbSchedContext := o }) :=
      fun r z h => by
        obtain ⟨y, hy, o, rfl⟩ := F1.keep.tcb r z h
        exact ⟨o, hy⟩
    have obj1 : ∀ r o, σ.kheap r = some o → (∀ y n, o ≠ .schedContext y n) → (∀ x, o ≠ .tcb x) →
        σ1.kheap r = some o := F1.keep.obj
    refine WP.spec_bind (obj.Sc.yield_from.val s1 c) ?_
    rintro yf rfl
    refine WP.spec_bind (obj.Tcb.is_null.spec _) ?_
    rintro bb rfl
    by_cases hy0 : L.mem s1 (scYieldFromA c) = 0#u64
    · -- no yielder
      rw [if_pos (by simpa using hy0), WP.spec_ok]
      have hn : x1.scYieldFrom = none := by rw [hyw, hy0, optRefS_zero]
      have mem : ((), σ1) ∈ (unbindFromSc (Z := Unit) (specPtr t) σ).1 :=
        unbindFromSc_memA hx hxsc m1 hk1 (by rw [hn]; exact rfl)
      have END : ScEndGA st Z N Rp m s s1 σ σ1 0#u64 0#u64 0#u64 0 :=
        ⟨F1.wr.mono fun _ h => Or.inl h, fun c => absurd rfl c, fun c => absurd rfl c, fun c => absurd rfl c,
          fun r z h => by
            obtain ⟨o, ho⟩ := tcb1 r z h
            exact ⟨_, o, ho, fun c => absurd rfl c.1, fun _ => rfl⟩,
          fun r z h => obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e),
          fun r z h => ⟨z.ntfnSc, obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e),
            fun c => absurd rfl c.1, fun _ => rfl⟩,
          fun r z h => ⟨z.replySc, obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e),
            fun c => absurd rfl c.1, fun _ => rfl⟩, M1, Y1⟩
      have reply : ReplyStackRelA (L.mem s1) Rp Z.C σ1 (scNameA m) stack := by
        refine J.reply.frame (fun r hr => ?_) (fun c _ z k hz => ?_) (fun r hr z hz => ?_)
        · obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep r hr
          have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s1 (wa r o) = L.mem s (wa r o) := by
            intro o o1 o2
            have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            refine F1.wr.mem_eq ?_ (J.ipc_offMA (Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)))
            show (wa r o).val % 8 = 0
            omega
          have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
          have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
          exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
        · obtain ⟨y, hy, e⟩ := Rp1 _ _ _ hz
          exact ⟨y, k, hy, e⟩
        · obtain ⟨z0, hz0, -⟩ := J.ep.reply r hr
          have := obj1 _ _ hz0 (fun _ _ e => by cases e) (fun _ e => by cases e)
          rw [hz] at this; cases this
          exact ⟨_, hz0, rfl⟩
      have nsw : NoSwA σ1 := S1.ns fun u c => J.noSwitch u c
      obtain ⟨J', w, osk, twS⟩ := J.rec_scEndA blk1 H1 S1.inv nsw F1' (Sched.qk_of mem) END (fun _ _ h => h) reply
        ⟨xs, ns, hk⟩ hQ7
      exact ⟨rfl, σ1, Q1, R1, _, 0#u64, 0, mem, J', w, osk, F1', S1.idle, END, twS⟩
    · -- `complete_yield_to` of the yielder
      rw [if_neg (by simpa using hy0)]
      have hyf : x1.scYieldFrom = some (specPtr (L.mem s1 (scYieldFromA c))) := by rw [hyw, optRefS_ne hy0]
      obtain ⟨u, hu, eu, hyu⟩ := Y1.frm c hc x1 n1 hk1 _ hyf
      have eyu : u = L.mem s1 (scYieldFromA c) := specPtr_inj eu
      generalize hyfd : L.mem s1 (scYieldFromA c) = yf at hy0 hyf eyu
      subst eyu
      have huH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
      refine WP.spec_mono (WP.spec_and (yield_complete_liveWithA H1 hst1 M1 Y1 a hc J.scNZ hy0 hyfd
        maxTicksToUs ticksToUs hmax (htu a))
        (Fl4ProofsA64.P1.schedcontext.complete_yield_to.blkS (st := st) hA s1 a u c blk1 (fun _ => huH) hcS)) ?_
      rintro ⟨s2, a2⟩ ⟨⟨ea2, σ2, -, H2, -, M2, Y2, -, -, -, -, scs, wr2, ev, far, d, done, v0, v1, v2⟩, blk2⟩
      simp only [WP.uncurry'_pair] at blk2
      obtain ⟨blk2, -⟩ := blk2
      dsimp only at ea2 H2 M2 Y2 wr2 v0 v1 v2 ⊢
      subst ea2
      rw [completeYieldToWith_eq_l4v] at ev
      have m2 : ((), σ2) ∈ (completeYieldTo (Z := Unit) (specPtr u) σ1).1 := by rw [ev]; exact rfl
      have mem : ((), σ2) ∈ (unbindFromSc (Z := Unit) (specPtr t) σ).1 :=
        unbindFromSc_memA hx hxsc m1 hk1 (by rw [hyf]; exact m2)
      obtain ⟨zy, hzy0, hzy⟩ := Y1.tcb u hu
      have hzy' : zy.tcbYieldTo = some (scNameA m c) := by
        rw [hzy, hyu]; simp [optScA, hc0, scNameA_eq]
      have K2 : RefK σ1 σ2 := completeYieldTo_refKA hzy0 hzy' hk1 m2
      have inv2 : LoopInvA σ2 m n := S1.inv.refK K2
      have nsw : NoSwA σ2 := fun v e => S1.ns J.noSwitch v (by rw [K2.1] at e; exact e)
      have F2 : SchedFrameA σ σ2 :=
        PreO.trans F1' ((inferInstance : SPresInst (completeYieldTo (Z := Unit) (specPtr u))).pres σ1 ((), σ2) m2)
      have hne : ∀ r o, σ1.kheap r = some o → (∀ x, o ≠ .tcb x) → (∀ y n, o ≠ .schedContext y n) →
          σ2.kheap r = σ1.kheap r := by
        intro r o h hn1 hn2
        refine far r (fun e => ?_) (fun e => ?_)
        · rw [e, hk1] at h; cases h; exact hn2 _ _ rfl
        · rw [e, hzy0] at h; cases h; exact hn1 _ rfl
      have END : ScEndGA st Z N Rp m s s2 σ σ2 0#u64 0#u64 u d := by
        refine ⟨(F1.wr.trans wr2).mono fun b hb => ?_, fun c => absurd rfl c, fun c => absurd rfl c,
          fun _ => ⟨hu, v0, v1, v2⟩, fun r z h => ?_, fun r z h => ?_, fun r z h => ?_, fun r z h => ?_, M2, Y2⟩
        · rcases hb with hb | (hb | hb | hb)
          · exact Or.inl hb
          · exact Or.inl (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl F1.sz F1.wr.1 hb)
          · exact Or.inr (Or.inr (Or.inr ⟨hy0, Or.inl hb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hy0, Or.inr hb⟩))
        · obtain ⟨o, ho⟩ := tcb1 r z h
          by_cases er : r = specPtr u
          · subst er
            have ez : zy = { z with tcbSchedContext := o } := by
              have e := hzy0.symm.trans ho
              simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
              exact e
            refine ⟨_, o, done _ hzy0, fun _ => ?_, fun c => absurd ⟨hy0, rfl⟩ c⟩
            rw [ez]
            rfl
          · refine ⟨_, o, (far r ?_ er).trans ho, fun c => absurd c.2 er, fun _ => rfl⟩
            intro e; rw [e, hk1] at ho; cases ho
        · have h1' := obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
          rw [hne r _ h1' (fun _ e => by cases e) (fun _ _ e => by cases e)]
          exact h1'
        · have h1' := obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
          exact ⟨z.ntfnSc, by rw [hne r _ h1' (fun _ e => by cases e) (fun _ _ e => by cases e)]; exact h1',
            fun c => absurd rfl c.1, fun _ => rfl⟩
        · have h1' := obj1 r _ h (fun _ _ e => by cases e) (fun _ e => by cases e)
          exact ⟨z.replySc, by rw [hne r _ h1' (fun _ e => by cases e) (fun _ _ e => by cases e)]; exact h1',
            fun c => absurd rfl c.1, fun _ => rfl⟩
      have reply : ReplyStackRelA (L.mem s2) Rp Z.C σ2 (scNameA m) stack := by
        refine J.reply.frame (fun r hr => ?_) (fun c _ z k hz => ?_) (fun r hr z hz => ?_)
        · obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep r hr
          have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s2 (wa r o) = L.mem s (wa r o) := by
            intro o o1 o2
            have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            have hw : IpcObjWA N E Rp (wa r o) := Or.inr (Or.inr ⟨r, hr, by omega, by omega⟩)
            refine END.wr.mem_eq (by show (wa r o).val % 8 = 0; omega) ?_
            rintro (x' | ⟨c0, -⟩ | ⟨c0, -⟩ | ⟨-, x'⟩)
            · exact J.ipc_offMA hw x'
            · exact c0 rfl
            · exact c0 rfl
            · rcases x' with (x' | x' | x') | x'
              · exact J.ipc_ne_tcbA hu (K := 256#u64) (by simp) hw x'.symm
              · exact J.ipc_ne_tcbA hu (K := 264#u64) (by simp) hw x'.symm
              · exact J.ipc_ne_tcbA hu (K := 272#u64) (by simp) hw x'.symm
              · exact J.ipc_ne_tcbA hu (K := 3472#u64) (by simp) hw x'.symm
          have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
          have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
          exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
        · obtain ⟨y, hy, e⟩ := Rp1 _ _ _ hz
          obtain ⟨y', hy', e'⟩ := (K2.2.1 _).scF hy
          exact ⟨y', k, hy', e'.2.1.trans e⟩
        · obtain ⟨z0, hz0, -⟩ := J.ep.reply r hr
          obtain ⟨o, ho, -, o2⟩ := END.re _ _ hz0
          rw [hz] at ho
          simp only [Option.some.injEq, KernelObject.reply.injEq] at ho
          exact ⟨z0, hz0, by rw [ho]; exact o2 (fun c => c.1 rfl)⟩
      obtain ⟨J', w, osk, twS⟩ := J.rec_scEndA blk2 H2 inv2 nsw F2 (Sched.qk_of mem) END (fun _ _ h => h) reply
        ⟨xs, ns, hk⟩ hQ7
      exact ⟨rfl, σ2, Q1, R1, _, u, d, mem, J', w, osk, F2, (congrArg (fun τ : Fl4SpecA64.State Unit => τ.idleThread) K2.1).trans S1.idle, END, twS⟩

end

end

end Fl4ProofsA64.P3
