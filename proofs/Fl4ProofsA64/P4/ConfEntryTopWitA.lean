/-
P4 (DESIGN.md §9), AArch64 confidentiality **W12-S3 Phase 3a: a joint non-vacuous witness of the finish premises of `ConfEntryTopA`** (`ConfEntryTopWitA`; prefix `cetw_`).

`cfe_finish_rr` (`fl4Finish_rr`) asks `K : Fl4Cst`, `aag.DomainsDistinct`, `hcls`, `ReadsEquiv` / `AffectsEquiv` and the single-run structure `CfFinPre` of the two
states after the body. Here all of them hold together on the VCPU scheduler pair of `ConfWitTopKernelVA/V2` (`wAagS`, the subject's thread `1` current with
its VCPU `6` active, the runs differ in the hidden thread `3`'s priority), with the reprogram flag set (`cetw_s q`):
* the flag is set because `fl4Awaken` is the relation `fl4TimerFires`: its two outcomes per run (`s`, `s{rt := true}`) must agree on the `ScPre` flag clause
  (`cetw_awk`, under `cfl4_NoBound`: `cetw_nb`); with the flag set the outcome is `s` itself;
* `cetw_sched_out`: the outcomes of `fl4Schedule` keep the heap and the current thread (`fl4Awaken`, `awaken`, `checkDomainTime`, `fl4SelectThread` are the identity,
  `fl4SwitchSchedContext` commits no time (`consumedTime = 0`), `fl4SetNextInterrupt` changes only the machine state rest);
* `cetw_finPre`: `CfFinPre` (`nbs`, `aw`, `sev`, `sc`, `act`, `n0` and the twins) at the pair; `cetw_witness`: every premise of `cfe_finish_rr` at the pair (the pair differs).
Named premises: [P] `OpaqueWA` only for `K : Fl4Cst` (`cetw_K`). No [J]/[W]. New module.
-/
import Fl4ProofsA64.P4.ConfEntryTopA
import Fl4ProofsA64.P4.ConfEntryIrqA
import Fl4ProofsA64.P4.ConfWitTopKernelV2
import Fl4ProofsA64.P3.A64Wit2ArchA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3
open Classical

noncomputable section

/-- The pair's states after the body: the world after the event of `ConfWitTopKernelVA`, with the reprogram flag set. -/
abbrev cetw_s (q : Priority) : State DetExt := { c11k_s q with reprogramTimer := true }

theorem cetw_k1 (q : Priority) : (cetw_s q).kheap 1 = some (.tcb tLk) := (c10s_k loD 1 (some (6, true)) q).1

theorem cetw_k7 (q : Priority) : (cetw_s q).kheap 7 = some (.schedContext scT 0) := c10s_D7 q

theorem cetw_nb (q : Priority) : cfl4_NoBound (cetw_s q) := fun t tc h => by
  rcases c10s_obj (d := loD) (th := 1) (c := some (6, true)) (q := q) (ko := .tcb tc) (show (c10s_D q).kheap t = _ from h) with
    ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  · simp [tLk, tLo, tcbF]
  · simp [c10s_t3L, c10s_t3, tcbF]

/-- `fl4Awaken` from a state with the flag set and no bound notification has the one outcome. -/
theorem cetw_awk {s : State DetExt} (hrt : s.reprogramTimer = true) (hnb : cfl4_NoBound s) (x : Unit × State DetExt) :
    x ∈ ((fl4Awaken : SMonad DetExt Unit) s).1 ↔ x = ((), s) := by
  show fl4TimerFires s x.2 ↔ x = ((), s)
  constructor
  · intro hf
    have key : ∀ t, fl4TimerFires s t → t = s := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        obtain ⟨σ1, h1, rfl⟩ := hstep
        rcases h1 with rfl | ⟨t, tc, n, b, hk, hb, -⟩
        · exact eq_rt' _ hrt
        · rw [hnb t tc hk] at hb; cases hb
    obtain ⟨a, y⟩ := x
    exact Prod.ext rfl (key y hf)
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem cetw_awaken (q : Priority) (x : Unit × State DetExt) : x ∈ ((awaken : SMonad DetExt Unit) (cetw_s q)).1 ↔ x = ((), cetw_s q) :=
  whileLoop_stop (cond_nil rfl)

theorem cetw_live (q : Priority) : isCurDomainExpired (cetw_s q) = false :=
  decide_eq_false fun h => maxTime_ne h.2

theorem cetw_select (limit : Nat) (q : Priority) (x : Unit × State DetExt) :
    x ∈ ((fl4SelectThread limit : SMonad DetExt Unit) (cetw_s q)).1 ↔ x = ((), cetw_s q) := by
  have hact : (cetw_s q).schedulerAction = .resumeCurThread := rfl
  have e1 : Outs (fl4SelectAction limit : SMonad DetExt Unit) (cetw_s q) {((), cetw_s q)} := by
    unfold fl4SelectAction
    exact Outs.bind1 (m := NonDet.get) (a := cetw_s q) (s' := cetw_s q) (fun _ => Iff.rfl) (Outs.when_false (not_not.mpr hact) _)
  have e2 : Outs (fl4SelectThread limit : SMonad DetExt Unit) (cetw_s q) {((), cetw_s q)} := by
    unfold fl4SelectThread
    exact Outs.bind1 e1 (Outs.modify_id _ (eq_act' _ hact))
  exact e2 x

theorem cetw_cons (q : Priority) : (cetw_s q).consumedTime = 0 := rfl

theorem cetw_tcbSc (q : Priority) :
    Outs (getTcbObjRef Tcb.tcbSchedContext (cetw_s q).curThread : SMonad DetExt (Option ObjRef)) (cetw_s q) {(tLk.tcbSchedContext, cetw_s q)} := by
  unfold getTcbObjRef threadGet
  have hg : getTcb (Z := DetExt) (cetw_s q).curThread (cetw_s q) = some tLk := by
    show getTcb (Z := DetExt) 1 (cetw_s q) = some tLk
    have k1 : (c11k_s q).kheap 1#64 = some (.tcb tLk) := cetw_k1 q
    simp [getTcb, readObject, k1]
  exact Outs.bind1 (m := NonDet.getsThe (getTcb (cetw_s q).curThread)) (a := tLk) (s' := cetw_s q) (Outs.getsThe' _ hg) (Outs.pure' _ _)

/-- The commit of the current context's time is the identity when no time was consumed. -/
theorem cetw_commit (q : Priority) : Outs (fl4CommitTime : SMonad DetExt Unit) (cetw_s q) {((), cetw_s q)} := by
  unfold fl4CommitTime
  refine Outs.bind1 (Outs.gets' (fun s : State DetExt => s.curSc) (cetw_s q)) ?_
  have c0 : (c11k_s q).consumedTime = 0 := cetw_cons q
  have hsc : readScActive (cetw_s q).curSc (cetw_s q) = some (scActive scT) := by
    show readScActive 7 (cetw_s q) = _
    have k7 : (c11k_s q).kheap 7#64 = some (.schedContext scT 0) := cetw_k7 q
    simp [readScActive, readSchedContext, readObject, k7, Bind.bind, ReaderT.bind, Lookup.oreturn]
  refine Outs.bind1 (m := getScActive (cetw_s q).curSc) (a := scActive scT) (s' := cetw_s q) (Outs.getsThe_eq _ hsc) ?_
  have hw : Outs (NonDet.when (scActive scT = true ∧ (cetw_s q).curSc ≠ idleScPtr) (do
      let consumed ← NonDet.gets fun s : State DetExt => s.consumedTime
      NonDet.when (0 < consumed) (do
        let robin ← isRoundRobin (cetw_s q).curSc
        if robin then refillBudgetCheckRoundRobin consumed else fl4RefillBudgetCheck consumed)
      updateSchedContext (cetw_s q).curSc fun sc => { sc with scConsumed := sc.scConsumed + consumed })) (cetw_s q) {((), cetw_s q)} := by
    by_cases hc : scActive scT = true ∧ (cetw_s q).curSc ≠ idleScPtr
    · unfold NonDet.when; rw [if_pos hc]
      refine Outs.bind1 (Outs.gets' (fun s : State DetExt => s.consumedTime) (cetw_s q)) ?_
      refine Outs.bind1 (Outs.when_false (by simp [c0]) (cetw_s q)) ?_
      exact outs_updateSchedContext_id (p := (cetw_s q).curSc) (cetw_k7 q) _ (by simp [c0])
    · exact Outs.when_false hc _
  refine Outs.bind1 hw ?_
  exact Outs.modify_id _ (by rw [← cetw_cons q])

theorem cetw_switch (q : Priority) : Outs (fl4SwitchSchedContext : SMonad DetExt Unit) (cetw_s q) {((), cetw_s q)} := by
  unfold fl4SwitchSchedContext
  refine Outs.bind1 (m := NonDet.get) (a := cetw_s q) (s' := cetw_s q) (fun _ => Iff.rfl) ?_
  refine Outs.bind1 (m := (getTcbObjRef Tcb.tcbSchedContext (cetw_s q).curThread >>= NonDet.assertOpt : SMonad DetExt ObjRef))
    (a := 7) (s' := cetw_s q) (Outs.bind1 (cetw_tcbSc q) (Outs.pure' _ _)) ?_
  refine Outs.bind1 (Outs.when_false (not_not.mpr (rfl : (7 : ObjRef) = (cetw_s q).curSc)) (cetw_s q)) ?_
  refine Outs.bind1 (Outs.gets' (fun r : State DetExt => r.reprogramTimer) (cetw_s q)) ?_
  have hrt : Outs (NonDet.when ((cetw_s q).reprogramTimer = true) (fl4CommitTime : SMonad DetExt Unit)) (cetw_s q) {((), cetw_s q)} := by
    unfold NonDet.when; rw [if_pos rfl]; exact cetw_commit q
  refine Outs.bind1 hrt ?_
  exact Outs.modify_id _ rfl

/-- The outcomes of the scheduling step keep the heap and the current thread. -/
theorem cetw_sched_out (limit : Nat) (timer : State DetExt → Fl4TimerView) (q : Priority) {x : Unit × State DetExt}
    (hx : x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) (cetw_s q)).1) : x.2.kheap = (cetw_s q).kheap ∧ x.2.curThread = 1 := by
  unfold fl4Schedule at hx
  obtain ⟨a0, ha0, h0⟩ := bind_mem hx
  obtain rfl := (cetw_awk rfl (cetw_nb q) a0).1 ha0
  obtain ⟨a, ha, h1⟩ := bind_mem h0
  obtain rfl := (cetw_awaken q a).1 ha
  obtain ⟨c, hc, h2⟩ := bind_mem h1
  obtain rfl := chk_out (cetw_live q) hc
  obtain ⟨z, hz, h3⟩ := bind_mem h2
  obtain rfl := (cetw_select limit q z).1 hz
  unfold fl4ScAndTimer at h3
  obtain ⟨y1, hy1, h4⟩ := bind_mem h3
  obtain rfl := (cetw_switch q y1).1 hy1
  obtain ⟨y2, hy2, h5⟩ := bind_mem h4
  have e2 : y2 = ((cetw_s q).reprogramTimer, cetw_s q) := hy2
  rw [e2] at h5
  rcases when_memS h5 with ⟨hc', hb⟩ | ⟨hc', e⟩
  · obtain ⟨y3, hy3, h6⟩ := bind_mem hb
    obtain ⟨r, hr⟩ := fl4SetNextInterrupt_mr timer _ y3 hy3
    have ez : x = ((), { y3.2 with reprogramTimer := false }) := h6
    rw [ez, hr]
    exact ⟨rfl, rfl⟩
  · rw [e]
    exact ⟨rfl, rfl⟩

/-! ### The premises of the pair -/

theorem cetw_chq (q : Priority) : ChQV wAagS ExL.lo (cetw_s q) :=
  have h := c11k_chq q
  { dom := h.dom, qdom := h.qdom, fpu := h.fpu, idle := h.idle
    v := { link := h.v.link, vdom := h.v.vdom, lab := h.v.lab, idleT := h.v.idleT, sil := h.v.sil, smask := h.v.smask } }

theorem cetw_aw (q : Priority) : AwInv wAagS ExL.lo (cetw_s q) :=
  have h := c11k_aw q
  { rqOk := h.rqOk, sorted := List.Pairwise.nil, dom := h.dom, swDom := h.swDom, cls := h.cls, scRead := h.scRead }

theorem cetw_sev (q q' : Priority) : sev_Pre wAagS ExL.lo (cetw_s q) (cetw_s q') :=
  have h := c11k2_sev q q'
  { qs := cetw_chq q, qt := cetw_chq q', vr := h.vr, idle := h.idle, cds := h.cds, cdt := h.cdt, dz := h.dz, irs := h.irs, irt := h.irt }

theorem cetw_scPre (q q' : Priority) : ScPre wAagS ExL.lo (cetw_s q) (cetw_s q') :=
  ⟨tLk, tLk, 7, 7, cetw_k1 q, cetw_k1 q', rfl, rfl, Or.inl ⟨rfl, canRead_lo (Or.inl rfl), canRead_lo (Or.inr rfl)⟩,
    Or.inl ⟨canRead_lo (Or.inr rfl), rfl⟩, ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩⟩

theorem cetw_act (limit : Nat) (timer : State DetExt → Fl4TimerView) (q : Priority) :
    ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) (cetw_s q)).1, ActOne wAagS x.2 := fun x hx => by
  have h := cetw_sched_out limit timer q hx
  refine ⟨tLk, ?_, rfl, fun _ sc hs => ?_⟩
  · rw [h.2, h.1]; exact cetw_k1 q
  · cases hs; exact canRead_lo (Or.inr rfl)

theorem cetw_n0 (limit : Nat) (timer : State DetExt → Fl4TimerView) (q : Priority) :
    ∀ x ∈ ((fl4Schedule limit timer : SMonad DetExt Unit) (cetw_s q)).1, ∀ tcb, x.2.kheap x.2.curThread = some (.tcb tcb) →
      tcb.tcbState ≠ .ext .runningVM := fun x hx tcb hk => by
  have h := cetw_sched_out limit timer q hx
  rw [h.2, h.1, cetw_k1] at hk
  cases hk
  simp [tLk, tLo, tcbF]

/-- **`CfFinPre` at the pair.** -/
theorem cetw_finPre (limit : Nat) (timer : State DetExt → Fl4TimerView) (q q' : Priority) :
    CfFinPre limit timer wAagS ExL.lo (cetw_s q) (cetw_s q') where
  nbs := cetw_nb q
  nbt := cetw_nb q'
  aw := fun x hx => by obtain rfl := (cetw_awk rfl (cetw_nb q) x).1 hx; exact cetw_aw q
  awT := fun x hx => by obtain rfl := (cetw_awk rfl (cetw_nb q') x).1 hx; exact cetw_aw q'
  sev := fun x hx y hy => by
    obtain rfl := (cetw_awk rfl (cetw_nb q) x).1 hx
    obtain rfl := (cetw_awk rfl (cetw_nb q') y).1 hy
    exact cetw_sev q q'
  sc := fun x hx y hy u hu v hv u' hu' v' hv' z hz z' hz' => by
    obtain rfl := (cetw_awk rfl (cetw_nb q) x).1 hx
    obtain rfl := (cetw_awk rfl (cetw_nb q') y).1 hy
    obtain rfl := (cetw_awaken q u).1 hu
    obtain rfl := (cetw_awaken q' v).1 hv
    obtain rfl := chk_out (cetw_live q) hu'
    obtain rfl := chk_out (cetw_live q') hv'
    obtain rfl := (cetw_select limit q z).1 hz
    obtain rfl := (cetw_select limit q' z').1 hz'
    exact ⟨cetw_scPre q q', ⟨scT, 0, cetw_k7 q⟩, ⟨scT, 0, cetw_k7 q'⟩⟩
  act := cetw_act limit timer q
  actT := cetw_act limit timer q'
  n0 := cetw_n0 limit timer q
  n0T := cetw_n0 limit timer q'

open Fl4ProofsA64.P3.Wit2 (OpaqueWA) in
/-- `K : Fl4Cst` from the facts about the `opaque` constants [P]. -/
theorem cetw_K (O : OpaqueWA) : Fl4Cst :=
  ⟨O.hlimit, O.hag, (show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans O.max.symm, O.hconv⟩

open Fl4ProofsA64.P3.Wit2 (OpaqueWA) in
/-- **The finish premises of `ConfEntryTopA` hold together, non-vacuously**: `K`, `DomainsDistinct`, `hcls`, the policy refinement of both states, `ReadsEquiv`,
`AffectsEquiv`, a pair that differs, `CfFinPre`; and then `fl4Finish_rr` gives the exit relation. -/
theorem cetw_witness {q q' : Priority} (hne : q ≠ q') (O : OpaqueWA) (limit : Nat) (timer : State DetExt → Fl4TimerView) :
    Fl4Cst ∧ wAagS.DomainsDistinct ∧ (∀ d, wAagS.canReadDomain d ∨ DomSil wAagS ExL.lo d) ∧
      PasRefined wAagS (cetw_s q) ∧ PasRefined wAagS (cetw_s q') ∧ ReadsEquiv wAagS (cetw_s q) (cetw_s q') ∧
      AffectsEquiv wAagS ExL.lo (cetw_s q) (cetw_s q') ∧ cetw_s q ≠ cetw_s q' ∧ CfFinPre limit timer wAagS ExL.lo (cetw_s q) (cetw_s q') ∧
      ∀ a ∈ ((fl4Finish limit timer : SMonad DetExt Unit) (cetw_s q)).1, ∀ b ∈ ((fl4Finish limit timer : SMonad DetExt Unit) (cetw_s q')).1,
        KernOut wAagS ExL.lo a.2 b.2 := by
  have K := cetw_K O
  have P := c10s_pair loD 1 (some (6, true)) hne
  have hI : ReadsEquiv wAagS (cetw_s q) (cetw_s q') := (c11k_after hne).1.rtSet true true
  have hA : AffectsEquiv wAagS ExL.lo (cetw_s q) (cetw_s q') := (c11k_after hne).2.rtSet true true
  have F := cetw_finPre limit timer q q'
  refine ⟨K, c10s_distinct, hcls_w, (c10s_ref loD 1 (some (6, true)) q).of_frame rfl rfl rfl rfl,
    (c10s_ref loD 1 (some (6, true)) q').of_frame rfl rfl rfl rfl, hI, hA, fun h => ?_, F, fun a ha b hb => ?_⟩
  · have e := (c10s_k loD 1 (some (6, true)) q).2.1.symm.trans
      ((congrArg (fun s : State DetExt => s.kheap 3) h).trans (c10s_k loD 1 (some (6, true)) q').2.1)
    exact hne (congrArg Tcb.tcbPriority (KernelObject.tcb.inj (Option.some.inj e)))
  · exact cfe_finish_rr limit timer K wAagS ExL.lo c10s_distinct hcls_w hI hA F ha hb

end

end Fl4ProofsA64.P4
