/-
P3 (aarch64, A64-P3 Stage 3, Lift 3): **SchedContext YieldTo, the switch arm, at the record**.

`decode_invocation` on a SchedContext cap with the YieldTo label at a syscall entry (`JSyscallA.scYieldSwitchRecA`),
for a bound schedulable thread of priority not below the caller's: no previous yielder, `resume` writes nothing,
`yield_switches` installs the yield links, dequeues the target, enqueues the caller and the target and sets
`chooseNewThread`; the caller stays `Restart` (its reply is `complete_yield_to`'s, not lifted). The spec invariants:
`RefK` for the links, `LoopInvA.queueC` for the queue steps (the caller is enqueued; the final action is
`chooseNewThread`) and `HT.enq` / `resched_fia` for `SchedValidA`.

Named premises:
* [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks`, `hCs`, `hmb`;
* [J] `hbound` (the bound thread's SC is this SC);
* [S] `h1` (`numNodes = 1`), `hyf` (no previous yielder), `hon` (the target is on this core), `hsch` (the target is
  schedulable), `hnlt` (its priority is not below the caller's).

The decode succeeds; the `Err` returns are not lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3ScYieldRqA
import Fl4ProofsA64.P3.Stage3TcbBodyA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- `LoopInvA` across a ready-queue change ending in `chooseNewThread`: the queued threads may include the current one
(`ctQ` is guarded by `resume_cur_thread`). -/
theorem LoopInvA.queueC {P : ObjRef → Prop} {σ σ' : State Unit} {m : McState} {n : Nat} (h : LoopInvA σ m n)
    (Q : QueueE P σ σ') (hA : σ'.schedulerAction = .chooseNewThread)
    (hP : ∀ y, P y → (∀ c < n, m.idleThreadOf c ≠ y) ∧ ∃ x, σ.kheap y = some (.tcb x) ∧ runnable x.tcbState = true) :
    LoopInvA σ' m n := by
  have e := Q.1
  have hk : σ'.kheap = σ.kheap := by rw [e]
  have hcur : σ'.curThread = σ.curThread := by rw [e]
  have hidle : σ'.idleThread = σ.idleThread := by rw [e]
  have hcsc : σ'.curSc = σ.curSc := by rw [e]
  have hrls : σ'.releaseQueue = σ.releaseQueue := by rw [e]
  have hnode : σ'.interruptIrqNode = σ.interruptIrqNode := by rw [e]
  have hct : ∀ k p, capTableAt k p σ' ↔ capTableAt k p σ := fun k p => by
    unfold capTableAt; rw [hk]
  have S := h.sinv
  refine
    { sinv :=
        { mc := S.mc
          view := by unfold McView; rw [hidle]; exact S.view
          curTcb := by rw [hk, hcur]; exact S.curTcb
          idleTcb := by rw [hk, hidle]; exact S.idleTcb
          onlyIdle := by rw [hk]; exact S.onlyIdle
          idleSc := by rw [hk, hidle]; exact S.idleSc
          curSc := by rw [hk, hcsc]; exact S.curSc
          ctQ := fun hres => by rw [hA] at hres; cases hres
          idleQ := fun d p c hc hm => by
            rcases Q.2 d p _ hm with a | a
            · exact S.idleQ d p c hc a
            · exact (hP _ a).1 c hc rfl
          rq := fun d p t hm => by
            rw [hk]
            rcases Q.2 d p t hm with a | a
            · exact S.rq d p t a
            · exact (hP _ a).2
          rls := fun t ht => by rw [hrls] at ht; rw [hk]; exact S.rls t ht
          rpos := by rw [hk]; exact S.rpos
          irqN := by
            obtain ⟨⟨⟨hinj, hcn⟩, hdom⟩, hsl, href⟩ := S.irqN
            refine ⟨⟨⟨?_, fun irq hi => ?_⟩, fun irq hi k hk' => ?_⟩, fun irq hi o b c ho hc => ?_,
              fun p o b c ho hc => ?_⟩
            · rw [hnode]; exact hinj
            · rw [hnode]; exact (hct _ _).2 (hcn irq hi)
            · rw [hnode] at hk'; exact hdom irq hi k ((hct _ _).1 hk')
            · rw [hk, hnode] at ho; exact hsl irq hi o b c ho hc
            · rw [hnode]; rw [hk] at ho; exact href p o b c ho hc
          zc := by
            have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
            unfold ZeroConsA; rw [hk, hcsc, hrls, hcons]; exact S.zc
          rlsRun := by unfold RlsRunA; rw [hrls, hk]; exact S.rlsRun
          curScReady := by
            have hcons : σ'.consumedTime = σ.consumedTime := by rw [e]
            have htime : σ'.curTime = σ.curTime := by rw [e]
            unfold CurRdyA; rw [hk, hcsc, hcons, htime]; exact S.curScReady
          faultSt := by unfold FaultStOkA; rw [hk]; exact S.faultSt }
      sidle := h.sidle.congr hk hidle (by rw [show σ'.curTime = σ.curTime by rw [e]]; exact Nat.le_refl _)
      sact :=
        { f1 := fun u eu => by rw [hA] at eu; cases eu
          f2 := by rw [hk, hcur]; exact h.sact.f2 } }

private theorem yieldInstallSw_specA {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n)) :
    (do
      setTcbObjRef (Z := Unit) tcbYieldToUpdate q (some p)
      setScObjRef scYieldFromUpdate p (some q)) σ = ({((), yieldPairStA σ p q x y n true)}, False) := by
  have hpq : p ≠ q := fun e => by rw [e, hk] at hs; cases hs
  let x' := {x with tcbYieldTo := some p}
  let y' := {y with scYieldFrom := some q}
  have hs' : (updKSc σ q (.tcb x')).kheap p = some (.schedContext y n) := by
    rw [updKSc_kheap, Function.update_of_ne hpq]
    exact hs
  change (threadSet _ q >>= fun _ => updateSchedContext p _) σ = _
  rw [nd_bind_oneSc (threadSet_eqSc _ hk)]
  change updateSchedContext p (fun z => {z with scYieldFrom := some q}) (updKSc σ q (.tcb x')) = _
  rw [Sched.updateSchedContext_eqA hs']
  have eq : updKSc (updKSc σ q (.tcb x')) p (.schedContext y' n) =
      updKSc (updKSc σ p (.schedContext y' n)) q (.tcb x') := by
    unfold updKSc
    rw [Function.update_comm hpq.symm]
  rw [eq]
  rfl

/-- The steps of the spec's switch arm, as states. -/
theorem yieldSwitch_stepsA {σ σq : State Unit} {p t ct : ObjRef} {y : SchedContext} {n : Nat} {xt xc : Tcb} {b : Bool}
    (hk : σ.kheap p = some (.schedContext y n)) (htb : y.scTcb = some t) (hsched : schedulable t σ = true)
    (hct : σ.curThread = ct) (htK : σ.kheap t = some (.tcb xt)) (hcK : σ.kheap ct = some (.tcb xc))
    (hnlt : ¬ xt.tcbPriority < xc.tcbPriority) (h : yieldSwitchA p σ = ({(b, σq)}, False)) :
    ∃ σd σe σf, ((), σd) ∈ (tcbSchedAction (Z := Unit) tcbSchedDequeue t (yieldPairStA σ p ct xc y n true)).1 ∧
      ((), σe) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue ct σd).1 ∧
      ((), σf) ∈ (tcbSchedAction (Z := Unit) tcbSchedEnqueue t σe).1 ∧
      ((), σq) ∈ (rescheduleRequired (Z := Unit) σf).1 ∧ b = false := by
  have e : yieldSwitchA p σ = (tcbSchedAction (Z := Unit) tcbSchedDequeue t >>= fun _ =>
      tcbSchedAction tcbSchedEnqueue ct >>= fun _ => tcbSchedAction tcbSchedEnqueue t >>= fun _ =>
      rescheduleRequired >>= fun _ => pure false) (yieldPairStA σ p ct xc y n true) := by
    have assoc {α β γ : Type} (f : SMonad Unit α) (g : α → SMonad Unit β) (k : β → SMonad Unit γ) :
        (f >>= g) >>= k = (f >>= fun x => g x >>= k) := funext (nd_bind_assocSc f g k)
    unfold yieldSwitchA
    rw [nd_bind_oneSc (getScTcb_eqSc hk), htb,
      nd_bind_oneSc (show Fl4Spec.NonDet.assertOpt (σ := State Unit) (some t) σ = ({(t, σ)}, False) from rfl),
      nd_gets_bindSc, hsched]
    simp only [↓reduceIte]
    rw [nd_gets_bindSc, hct, nd_bind_oneSc (threadGet_eqSc _ htK), nd_bind_oneSc (threadGet_eqSc _ hcK),
      if_neg hnlt, ← assoc, nd_bind_oneSc (yieldInstallSw_specA hcK hk)]
  have hm : (b, σq) ∈ (yieldSwitchA p σ).1 := by rw [h]; exact Set.mem_singleton _
  rw [e] at hm
  obtain ⟨⟨u1, σd⟩, h1, hm⟩ := mem_bindA.1 hm
  obtain ⟨⟨u2, σe⟩, h2, hm⟩ := mem_bindA.1 hm
  obtain ⟨⟨u3, σf⟩, h3, hm⟩ := mem_bindA.1 hm
  obtain ⟨⟨u4, σg⟩, h4, hm⟩ := mem_bindA.1 hm
  have em : (b, σq) = (false, σg) := hm
  obtain ⟨eb, es⟩ := Prod.mk.inj em
  subst es
  exact ⟨σd, σe, σf, h1, h2, h3, h4, eb⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}

/-- `yield_to` with no previous yielder, a no-op `resume` and a switching `yield_switches`. -/
theorem yieldTo_switch_concA {s1 sq : S} {a : A} {sc ct : U64} (call : Bool)
    (hF : L.mem s1 (scYieldFromA sc) = 0#u64) (eres : schedcontext.resume st ar s1 a sc = ok (s1, a))
    (hcur : sched.cur_thread st s1 = ok ct) (hsw : schedcontext.yield_switches st s1 sc ct = ok (true, sq)) :
    schedcontext.yield_to st ar s1 a sc call = ok (sq, a) := by
  have hfrom0 : obj.Sc.yield_from st sc s1 = ok 0#u64 := by
    unfold obj.Sc.yield_from layout.sc.YIELD_FROM
    simp only [lift, bind_ok]
    rw [show wa sc 56#u64 = scYieldFromA sc by unfold scYieldFromA layout.sc.YIELD_FROM; rfl, L.read_eq, hF]
  unfold schedcontext.yield_to
  rw [hfrom0, bind_ok, eq_of_spec_fd (obj.Tcb.is_null.spec _), bind_ok]
  simp only [decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [eres, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hcur, bind_ok, hsw, bind_ok]
  simp only [uncurry_apply_pair, ↓reduceIte]

end

/-- The spec's `yield_to` when `yieldSwitchA` switches: no reply. -/
theorem yieldTo_noReturn_specA {σ σq : State Unit} {p : ObjRef} {y : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext y n)) (hf0 : y.scYieldFrom = none)
    (hres : schedContextResume (Z := Unit) p σ = ({((), σ)}, False))
    (esw : yieldSwitchA p σ = ({(!true, σq)}, False)) :
    invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo p) σ = ({([], σq)}, False) := by
  change Fl4SpecA64.schedContextYieldTo (Z := Unit) p σ = _
  have assoc {α β γ : Type} (f : SMonad Unit α) (g : α → SMonad Unit β) (k : β → SMonad Unit γ) :
      (f >>= g) >>= k = (f >>= fun x => g x >>= k) := funext (nd_bind_assocSc f g k)
  have eq : schedContextYieldTo (Z := Unit) p = (do
      completeScYielderA p
      schedContextResume p
      let b ← yieldSwitchA p
      if b then returnConsumed p else pure []) := by
    unfold schedContextYieldTo yieldSwitchA completeScYielderA
    simp only [assoc]
  have e0 : completeScYielderA p σ = ({((), σ)}, False) := by
    unfold completeScYielderA
    rw [nd_bind_oneSc (getScYieldFrom_eqA hk), hf0, Fl4Spec.NonDet.when, if_neg (by simp)]
    rfl
  rw [eq, nd_bind_oneSc e0, nd_bind_oneSc hres, nd_bind_oneSc esw]
  rfl

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

set_option maxHeartbeats 4000000 in
/-- **SchedContext YieldTo's switch arm at a syscall entry** (module docstring). -/
theorem JSyscallA.scYieldSwitchRecA
    (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    {slot lbl len buf sc sz : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .SchedContext sc sz)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hlbl : lbl = fl4_abi.label.SchedContextYieldTo)
    (ht0 : L.mem s (scTcbA sc) ≠ 0#u64) (hne : L.mem s (scTcbA sc) ≠ L.curW s)
    (hy : L.mem s (yieldA (L.curW s)) = 0#u64) (hyf : L.mem s (scYieldFromA sc) = 0#u64)
    (hon : L.mem s (affA (L.mem s (scTcbA sc))) = L.cpu s) (hbound : L.mem s (scA (L.mem s (scTcbA sc))) = sc)
    (hprio : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) > L.mem s (mcpA (L.curW s)))
    (hnlt : ¬ L.mem s (prioA (L.mem s (scTcbA sc))) < L.mem s (prioA (L.curW s)))
    (hsch : ∀ xc, σ.kheap σ.curThread = some (.tcb xc) →
      schedulable (specPtr (L.mem s (scTcbA sc))) (stUpdA σ σ.curThread xc .restart) = true) :
    ∃ xc σ1 σ2 s2, σ.kheap σ.curThread = some (.tcb xc) ∧ σ1 = stUpdA σ σ.curThread xc .restart ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeSchedContext (Z := Unit) (.invokeSchedContextYieldTo (specPtr sc)) σ1 = ({([], σ2)}, False) ∧
      syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
        ok (.Ok (), s2, a) ∧
      ∃ Q Rl, JStage3A st AR { Z with Q := Q, R := Rl } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m ∧ Sched.BodyEndA σ σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM := J.toJStage3EntryA.curNotVmA
  obtain ⟨xc, hkc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA RS.pl.choose_spec.choose_spec.choose_spec.choose_spec
    RS.sym RS.run hnvm RS.cur RS.vs RS.vc
  have T0 := J.toJStage3A.toTA J.sact J.noSwitch
  have hH : H sc = some (.sc sz.val) := (T0.capTy slot hslot).2.2.2.1 sc sz hcap
  have hcH : sc ∈ H.scs := ⟨_, hH⟩
  have hc : sc ∈ Z.C := by rw [← J.scs]; exact hcH
  have hci : specPtr sc ≠ m.idleScOf m.curCore := T0.ciSc slot hslot sc sz hcap
  have hname : scNameA m sc = specPtr sc := by unfold scNameA; rw [if_neg hci]
  have hC0 : sc ≠ 0#u64 := by
    obtain ⟨-, -, hX, -, -⟩ := BXI.blk J.sys.ent.bxi
    exact hX.1.sc0 sc hcH
  have hCz : ∀ c ∈ Z.C, c ≠ 0#u64 := J.scNZ
  obtain ⟨t, htd⟩ : ∃ t, t = L.mem s (scTcbA sc) := ⟨_, rfl⟩
  obtain ⟨c0, hc0d⟩ : ∃ c, c = L.curW s := ⟨_, rfl⟩
  rw [← htd] at ht0 hne hprio hon hbound hnlt hsch
  rw [← hc0d] at hne hprio hy hst J1 hnlt
  have ht : t ∈ Z.T := by
    rw [htd] at ht0 ⊢; rw [← J.tcbs]; exact T0.blkA.2.2.1.2.2.yt.1 sc hcH ht0
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  have hcZ : c0 ∈ Z.T := by rw [hc0d]; exact J.sr.curT
  have hcH0 : c0 ∈ H.tcbs := by rw [J.tcbs]; exact hcZ
  have hca : TcbAddr c0 := J.sr.core.tcbs _ hcZ
  have hta : TcbAddr t := J.sr.core.tcbs t ht
  have hstall : (if t != 0#u64 then smp.remote_tcb_stall st ar s a t else ok (s, a)) = ok (s, a) := by
    rw [htd]; exact J.scStallA hCs h1 hslot hcap
  obtain ⟨s1, hs1⟩ : ∃ q, q = L.wr s (stA c0) sched.TS_RESTART := ⟨_, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ q, q = stUpdA σ σ.curThread xc .restart := ⟨_, rfl⟩
  rw [← hs1] at hst J1
  rw [← hσ1] at hsp J1
  have sA : Aligned (stA c0) := by rw [stA_eq]; exact field_aligned hca (by simp) (by simp)
  have farT : ∀ u : U64, TcbAddr u → ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (u = c0 → K.val ≠ 3328) →
      L.mem s1 (wa u K) = L.mem s (wa u K) := fun u hu K k1 k2 k3 => by
    rw [hs1]
    refine mem_wr_ne' sA (field_aligned hu k1 k2) ?_
    rw [stA_eq]
    exact field_ne (K2 := K) hca hu (by simp) k1 (fun e => by simpa using Ne.symm (k3 e.symm))
  have farS : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → L.mem s1 (wa t K) = L.mem s (wa t K) :=
    fun K k1 k2 => farT t hta K k1 k2 (fun e => absurd e hne)
  obtain ⟨y0, n0, hk0, hy0⟩ := J.sr.scr.sc sc hc
  obtain ⟨y1, n1, hk1, hy1⟩ := J1.sr.scr.sc sc hc
  have hkk : σ1.kheap (scNameA m sc) = some (.schedContext y0 n0) := by
    simp only [hσ1, stUpdA, setObjA]
    rw [Function.update_of_ne (fun e => by rw [e, hkc] at hk0; cases hk0)]; exact hk0
  rw [hkk] at hk1
  cases hk1
  have optInj : ∀ u v : U64, optRefS u = optRefS v → u = v := fun u v h => by
    by_cases hu : u = 0#u64 <;> by_cases hv : v = 0#u64
    · exact hu.trans hv.symm
    · rw [hu, optRefS_zero, optRefS_ne hv] at h; cases h
    · rw [hv, optRefS_zero, optRefS_ne hu] at h; cases h
    · rw [optRefS_ne hu, optRefS_ne hv] at h
      exact specPtr_inj (Option.some.inj h)
  have hT1 : L.mem s1 (scTcbA sc) = t := by
    apply optInj
    rw [scTcbA_eqSc, ← hy1.tcb, hy0.tcb, ← scTcbA_eqSc, htd]
  have a56 : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
  have hF1 : L.mem s1 (scYieldFromA sc) = 0#u64 := by
    apply optInj
    rw [a56, ← hy1.yieldFrom, hy0.yieldFrom, ← a56, hyf]
  have hbound1 : L.mem s1 (scA t) = sc := (farS 3464#u64 (by simp) (by simp)).trans hbound
  have hy1' : L.mem s1 (yieldA c0) = 0#u64 :=
    (farT c0 hca 3472#u64 (by simp) (by simp) (fun _ => by simp)).trans hy
  have hon1 : L.mem s1 (affA t) = L.cpu s1 := yieldAffKeepA J.sr J1.sr ht ht hon
  have states1 : StEqA Z.T (L.mem s1) σ1 := fun u hu y hy => (J1.ep.at_tcb hu hy).st
  have hsched : schedulable (specPtr t) σ1 = true := by rw [hσ1]; exact hsch xc hkc
  have R1 := yield_resume_noopA (ar := ar) J1.sr states1 a hc hC0 ht hon1 hT1 hbound1 (hmb a)
  obtain ⟨⟨s1', a'⟩, eres, ⟨er, hres⟩⟩ := exists_of_specA R1
  cases er
  obtain ⟨hrunS, hnrS⟩ := schedulable_partsA hsched
  have ccur : σ1.curThread = specPtr c0 := by rw [hσ1, hc0d]; exact J.j.1.sch.curThread
  have hcurW1 : L.curW s1 = c0 := specPtr_inj (J1.j.1.sch.curThread.symm.trans ccur)
  have hcur1 : sched.cur_thread st s1 = ok c0 :=
    (eq_of_spec_fd (sched.cur_thread.spec s1)).trans (congrArg ok hcurW1)
  have hbx1 := J1.sys.ent.bxi
  have hcore : L.mem s1 (scCoreA sc) = L.cpu s1 := by
    have affS : ScAff st H.tcbs s1 := hbx1.2.2.1.2.2.aff
    have e := affS.core_eq htH (fun h => hC0 (hbound1.symm.trans h))
    rw [hbound1] at e
    exact e.symm.trans hon1
  -- the caller's facts
  have sact1 : SActA σ1 :=
    ⟨fun u h => by rw [hσ1] at h ⊢; exact J.sact.f1 u h,
      ⟨{ xc with tcbState := .restart }, by simp only [hσ1, stUpdA, setObjA, Function.update_self],
        Or.inr (Or.inl rfl)⟩⟩
  have hcK : σ1.kheap (specPtr c0) = some (.tcb { xc with tcbState := .restart }) := by
    rw [← ccur]; simp only [hσ1, stUpdA, setObjA, Function.update_self]
  obtain ⟨xt, htK, -, -, htp⟩ := J1.sr.rest.prio t ht
  obtain ⟨xc1, hcK', -, -, hcp⟩ := J1.sr.rest.prio c0 hcZ
  rw [hcK] at hcK'
  cases hcK'
  have ptS : L.mem s1 (prioA t) = L.mem s (prioA t) := farS 3448#u64 (by simp) (by simp)
  have pcS : L.mem s1 (prioA c0) = L.mem s (prioA c0) := farT c0 hca 3448#u64 (by simp) (by simp) (fun _ => by simp)
  have pri : L.mem s1 (prioA t) < L.mem s1 (prioA c0) ↔ xt.tcbPriority < xc.tcbPriority := by
    rw [UScalar.lt_equiv, BitVec.lt_def, ← htp, ← hcp]
  have hnltS : ¬ xt.tcbPriority < xc.tcbPriority := fun h => hnlt (by rw [← ptS, ← pcS]; exact pri.2 h)
  have hrc : ∀ x, σ1.kheap (specPtr c0) = some (.tcb x) → runnable x.tcbState = true := fun x hx => by
    rw [hcK] at hx; cases hx; rfl
  have hncr : specPtr c0 ∉ σ1.releaseQueue := by
    have RSc := RS.cur
    have hiq0 : (L.mem s1 (inqA c0) &&& sched.Q_RELEASE) = 0#u64 := by
      rw [show inqA c0 = wa c0 3592#u64 from rfl, farT c0 hca 3592#u64 (by simp) (by simp) (fun _ => by simp), hc0d]
      exact RSc.1
    have hon0 : L.mem s1 (affA c0) = L.cpu s1 := by rw [← hcurW1]; exact J1.sr.curOn
    exact (J1.sr.relOn hcZ hon0).1 hiq0
  -- the switch
  have Q1 := J1.yieldQueueA
  obtain ⟨⟨rb, sq⟩, esw, σq, Q', hspecSw, Hq, szq, -, wq⟩ := exists_of_specA
    (yield_switches_localA (st := st) (sc := sc) (t := t) (ct := c0) Q1 hc ht hcZ hne hCz hcore hon1 hcurW1 hT1
      hy1' hF1 hrc hncr)
  simp only at hspecSw Hq wq
  have htb : y0.scTcb = some (specPtr t) := by rw [hy0.tcb, ← scTcbA_eqSc, ← htd, optRefS_ne ht0]
  have hf0 : y0.scYieldFrom = none := by rw [hy0.yieldFrom, ← a56, hyf, optRefS_zero]
  obtain ⟨σd, σe, σf, md, me, mf, mr, eb⟩ :=
    yieldSwitch_stepsA hkk htb hsched ccur htK hcK hnltS hspecSw
  have erb : rb = true := by cases rb <;> simp at eb ⊢
  subst erb
  -- the spec states
  set xr : Tcb := { xc with tcbState := .restart } with hxr
  set σi := yieldPairStA σ1 (scNameA m sc) (specPtr c0) xr y0 n0 true with hσi
  have hpc : scNameA m sc ≠ specPtr c0 := fun e => by rw [e, hcK] at hkk; cases hkk
  set xi : Tcb := { xr with tcbYieldTo := some (scNameA m sc) } with hxi
  set yi : SchedContext := { y0 with scYieldFrom := some (specPtr c0) } with hyi
  have kiK : ∀ q, σi.kheap q = if q = specPtr c0 then some (.tcb xi)
      else if q = scNameA m sc then some (.schedContext yi n0) else σ1.kheap q := fun q => by
    simp only [hσi, yieldPairStA, updKSc_kheap, Function.update_apply, ↓reduceIte, hxi, hyi]
  -- the spec invariants
  have Ri : RefK σ1 σi := by
    refine ⟨rfl, fun q => ?_, fun hr => ?_⟩
    swap
    · refine ⟨fun y k h => ?_, fun hc y k h a => ?_⟩
      · rw [kiK] at h
        split_ifs at h with e1 e2
        · cases h
        · cases h; exact hr.1 y0 n0 (by rw [e2]; exact hkk)
        · exact hr.1 y k h
      · rw [kiK] at h
        split_ifs at h with e1 e2
        · cases h
        · cases h; exact hr.2 hc y0 n0 (by show σ1.kheap σi.curSc = _; rw [e2]; exact hkk) a
        · exact hr.2 hc y k h a
    rw [kiK]
    by_cases e1 : q = specPtr c0
    · rw [if_pos e1, e1, hcK]; exact .tcb _ _ ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    rw [if_neg e1]
    by_cases e2 : q = scNameA m sc
    · rw [if_pos e2, e2, hkk]; exact .sc _ _ _ ⟨rfl, rfl, rfl, id⟩
    rw [if_neg e2]; exact .same _
  have L1 : LoopInvA σ1 m n := ⟨J1.sinv, J1.sidle, sact1⟩
  have Li := L1.refK Ri
  have Sd := tcbSchedAction_shapeA tcbSchedDequeue (fun _ _ _ h => Or.inr (List.mem_filter.1 h).1) (specPtr t) md
  have Se := tcbSchedAction_shapeA tcbSchedEnqueue (fun _ _ _ h => tcbSchedEnqueue_memA h) (specPtr c0) me
  have Sf := tcbSchedAction_shapeA tcbSchedEnqueue (fun _ _ _ h => tcbSchedEnqueue_memA h) (specPtr t) mf
  have Sr := rescheduleRequired_memA mr
  have af : σf.schedulerAction = σ.schedulerAction := by
    rw [show σf.schedulerAction = σe.schedulerAction from Sf.2, show σe.schedulerAction = σd.schedulerAction from Se.2,
      show σd.schedulerAction = σi.schedulerAction from Sd.2, hσi, hσ1]
    rfl
  have Qall : QueueE (fun y => y = specPtr t ∨ y = specPtr c0) σi σq :=
    ((Sd.1.mono fun _ h => Or.inl h).trans (Se.1.mono fun _ h => Or.inr h)).trans
      ((Sf.1.mono fun _ h => Or.inl h).trans (Sr.1.mono fun y p => absurd (af ▸ p.1) (J.noSwitch y)))
  have tc : specPtr t ≠ specPtr c0 := fun e => hne (specPtr_inj e)
  have tp : specPtr t ≠ scNameA m sc := fun e => by rw [e, hkk] at htK; cases htK
  have kit : σi.kheap (specPtr t) = some (.tcb xt) := by rw [kiK, if_neg tc, if_neg tp]; exact htK
  have kic : σi.kheap (specPtr c0) = some (.tcb xi) := by rw [kiK, if_pos rfl]
  have rxt : runnable xt.tcbState = true := hrunS xt htK
  have Lq : LoopInvA σq m n := by
    refine Li.queueC Qall Sr.2 fun y hy => ?_
    have fin : ∀ z, σi.kheap y = some (.tcb z) → runnable z.tcbState = true →
        (∀ c < n, m.idleThreadOf c ≠ y) ∧ ∃ x, σi.kheap y = some (.tcb x) ∧ runnable x.tcbState = true := by
      refine fun z hz rz => ⟨fun c hc e => ?_, z, hz, rz⟩
      obtain ⟨w, hw, hw'⟩ := Li.sidle.f3 c hc
      rw [e, hz] at hw
      cases hw
      rw [hw'] at rz
      cases rz
    rcases hy with e | e
    · subst e; exact fin xt kit rxt
    · subst e; exact fin xi kic rfl
  have actK : ∀ q, ScActiveAtA σ1 q → ScActiveAtA σi q := fun q ⟨y, k, e, a⟩ => by
    have q1 : q ≠ specPtr c0 := fun h => by rw [h, hcK] at e; cases e
    by_cases q2 : q = scNameA m sc
    · rw [q2, hkk] at e
      cases e
      exact ⟨yi, n0, by rw [kiK, if_neg q1, if_pos q2], a⟩
    · exact ⟨y, k, by rw [kiK, if_neg q1, if_neg q2]; exact e, a⟩
  have tgt : TgtA (specPtr t) σi := by
    obtain ⟨⟨x, q, e1, e2, a1⟩, b, -⟩ := schedulable_actA hsched
    exact ⟨⟨x, q, by rw [kiK, if_neg tc, if_neg (fun h => by rw [← h, e1] at hkk; cases hkk)]; exact e1, e2,
      actK q a1⟩, b⟩
  have tgc : TgtA (specPtr c0) σi := by
    have hci' : σ1.curThread ≠ σ1.idleThread := fun e => by
      obtain ⟨z, hz, hs⟩ := J1.sinv.idleTcb
      rw [← e, ccur, hcK] at hz
      cases hz
      cases hs
    have hres' : σ1.schedulerAction = .resumeCurThread := by rw [hσ1]; exact J.act
    obtain ⟨⟨x, q, e1, e2, a1⟩, b⟩ := J1.schedValid.act hres' hci'
    rw [ccur, hcK] at e1
    cases e1
    rw [ccur] at b
    exact ⟨⟨xi, q, kic, e2, actK q a1⟩, b⟩
  have svq : SchedValidA σq := by
    let R := fun τ : State Unit => TgtA (specPtr t) τ ∧ TgtA (specPtr c0) τ
    have hR : ∀ τ f, R τ → R { τ with readyQueues := f } := fun _ f h => ⟨h.1.rq f, h.2.rq f⟩
    have hRa : ∀ τ a, R τ → R { τ with schedulerAction := a } := fun _ a h => ⟨h.1.act a, h.2.act a⟩
    have svi : SchedValidA σi := J1.schedValid.refKA Ri
    have h2 := HT.deq (specPtr t) R hR σi ⟨Sched.SchedValidA.toFIA svi, tgt, tgc⟩ _ md
    have h3 := HT.enq (specPtr c0) R hR σd ⟨h2.1, h2.2, h2.2.2.1, h2.2.2.2⟩ _ me
    have h4 := HT.enq (specPtr t) R hR σe ⟨h3.1, h3.2, h3.2.1.1, h3.2.1.2⟩ _ mf
    have h5 := resched_fia R hR hRa σf ⟨h4.1, h4.2⟩ _ mr
    exact h5.1.1.toA h5.1.2
  -- the spec state
  have eqq : σq = { σi with readyQueues := σq.readyQueues, schedulerAction := .chooseNewThread } := by
    have h := Qall.1
    rw [show σq.schedulerAction = .chooseNewThread from Sr.2] at h
    exact h
  have kq : σq.kheap = σi.kheap := congrArg (fun z => z.kheap) eqq
  have kqK : ∀ q, σq.kheap q = if q = specPtr c0 then some (.tcb xi)
      else if q = scNameA m sc then some (.schedContext yi n0) else σ1.kheap q := fun q => by
    rw [kq]; exact kiK q
  have fwdT : ∀ q z, σ1.kheap q = some (.tcb z) → ∃ w, σq.kheap q = some (.tcb w) ∧
      w = { z with tcbYieldTo := w.tcbYieldTo } := fun q z h => by
    by_cases e : q = specPtr c0
    · rw [e, hcK] at h
      cases h
      exact ⟨xi, by rw [kqK, if_pos e], rfl⟩
    · exact ⟨z, by rw [kqK, if_neg e, if_neg (fun h' => by rw [← h', h] at hkk; cases hkk)]; exact h, rfl⟩
  have bwdT : ∀ q w, σq.kheap q = some (.tcb w) → ∃ z, σ1.kheap q = some (.tcb z) ∧
      w = { z with tcbYieldTo := w.tcbYieldTo } := fun q w h => by
    rw [kqK] at h
    split at h
    · rename_i e
      cases h
      exact ⟨xr, e ▸ hcK, rfl⟩
    split at h
    · cases h
    · exact ⟨w, h, rfl⟩
  have keepO : ∀ q o, σ1.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z k, o ≠ .schedContext z k) →
      σq.kheap q = some o := fun q o h n1 n2 => by
    rw [kqK, if_neg (fun e => by rw [e, hcK] at h; exact n1 _ (Option.some.inj h).symm),
      if_neg (fun e => by rw [e, hkk] at h; exact n2 _ _ (Option.some.inj h).symm)]
    exact h
  have backO : ∀ q o, σq.kheap q = some o → (∀ z, o ≠ .tcb z) → (∀ z k, o ≠ .schedContext z k) →
      σ1.kheap q = some o := fun q o h n1 n2 => by
    rw [kqK] at h
    split at h
    · exact absurd (Option.some.inj h).symm (n1 _)
    split at h
    · exact absurd (Option.some.inj h).symm (n2 _ _)
    · exact h
  have scF : ∀ q y k, σ1.kheap q = some (.schedContext y k) → ∃ y', σq.kheap q = some (.schedContext y' k) ∧
      y'.scReplies = y.scReplies := fun q y k h => by
    have q1 : q ≠ specPtr c0 := fun e => by rw [e, hcK] at h; cases h
    by_cases q2 : q = scNameA m sc
    · rw [q2, hkk] at h
      cases h
      exact ⟨yi, by rw [kqK, if_neg q1, if_pos q2], rfl⟩
    · exact ⟨y, by rw [kqK, if_neg q1, if_neg q2]; exact h, rfl⟩
  have F : SchedFrameA σ1 σq := by
    have e1 := SchedFrameA.upd_sc (y' := yi) hkk
    have hcA : (Function.update σ1.kheap (scNameA m sc) (some (.schedContext yi n0))) (specPtr c0) =
        some (.tcb xr) := by rw [Function.update_of_ne hpc.symm]; exact hcK
    have e2 := SchedFrameA.upd_tcb (σ := { σ1 with
      kheap := Function.update σ1.kheap (scNameA m sc) (some (.schedContext yi n0)) }) (x' := xi) hcA ⟨rfl, rfl, rfl⟩
    have e3 : SchedFrameA σi σq := SchedFrameA.of_eq kq (congrArg (fun z => z.interruptStates) eqq)
      (congrArg (fun z => z.interruptIrqNode) eqq) (congrArg (fun z => z.archState.armAsidTable) eqq)
      (congrArg (fun z => z.cdt) eqq) (congrArg (fun z => z.isOriginalCap) eqq)
      (congrArg (fun z => z.machineState.underlyingMemory) eqq)
      (congrArg (fun z => z.archState.armCurrentVcpu) eqq)
    exact PreO.trans e1 (PreO.trans e2 e3)
  have Qk : QKeepA σ1 σq := QKeepA.ofBwd (D := ⟨congrArg (fun z => z.domainIndex) eqq,
      congrArg (fun z => z.domainStartIndex) eqq, congrArg (fun z => z.domainList) eqq, congrArg (fun z => z.archState.armUsGlobalVspace) eqq⟩) fun q o h => by
    rw [kqK] at h
    split at h
    · rename_i e
      cases h
      exact ⟨.tcb xr, by rw [e]; exact hcK, QObjA.ofTcb rfl⟩
    split at h
    · rename_i e
      cases h
      exact ⟨.schedContext y0 n0, by rw [e]; exact hkk, QObjA.ofSc fun hr => ⟨hr, id⟩⟩
    · exact ⟨o, h, QObjA.refl o⟩
  -- the concrete words
  have hP := J1.iplaced
  have yv : (yieldA c0).val = c0.val + 3472 := field_val hca (K := 3472#u64) (by simp)
  have wb : WritesIn st s1 sq (SchedStepNWA (st := st) N E Rp Z m σ1 s1) := wq.mono fun b hb => by
    rcases hb with hb | hb
    · exact Or.inl (Or.inl hb)
    refine Or.inl (Or.inr ⟨c0, hcZ, by rw [hb, yv]; omega, by rw [hb, yv]; omega, ?_, ?_⟩)
    · rw [hb]; exact field_ne (K1 := 3472#u64) (K2 := 3664#u64) hca hca (by simp) (by simp) (fun _ => by simp)
    · rw [hb]; exact field_ne (K1 := 3472#u64) (K2 := 3672#u64) hca hca (by simp) (by simp) (fun _ => by simp)
  have qk : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3464 → K.val ≠ 3472 → K.val ≠ 3480 →
      K.val ≠ 3488 → K.val ≠ 3592 → L.mem sq (wa u K) = L.mem s1 (wa u K) := fun u hu K k1 k2 n1 n0' n2 n3 n4 => by
    have hua := J1.sr.core.tcbs u hu
    refine wq.mem_eq (field_aligned hua k1 k2) fun h => ?_
    rcases h with h | h
    · exact tcbWordNotMWrA J1.sr.toSchedSRN hu k1 n1 n2 n3 n4 h
    · exact field_ne (K2 := 3472#u64) hua hca k1 (by simp) (fun _ => by simpa using n0') h
  -- a word of a placed object other than a TCB is not the caller's yield word
  have yobj : ∀ p k, Z.th p = some k → k ≠ .tcb → ∀ b : U64, p.val ≤ b.val → b.val < p.val + k.size →
      b ≠ yieldA c0 := fun p k hp hk b h1' h2' e => by
    have hth : Z.th c0 = some .tcb := (J1.sr.thT c0).2 hcZ
    have hpc' : p ≠ c0 := fun h => by rw [h, hth] at hp; exact hk (Option.some.inj hp).symm
    have := J1.sr.place.apart p c0 k .tcb hp hth hpc'
    have hsz : ObjKindA.size .tcb = 4096 := rfl
    have ev := congrArg UScalar.val e
    rw [yv] at ev
    omega
  have yE : ∀ b, EFoot Z.T E Rp Bf b → b ≠ yieldA c0 := by
    rintro b (⟨q, hq, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, h⟩ | h) e
    · refine yobj q _ (J1.ipcPlace.endpoint q hq) (by intro h'; cases h') b (by omega) ?_ e
      simp only [ObjKindA.size]; omega
    · refine yobj r _ (J1.ipcPlace.reply r hr) (by intro h'; cases h') b (by omega) ?_ e
      simp only [ObjKindA.size]; omega
    · have hua := hP.e.tcb u hu
      have a1 : u.val % 4096 = 0 := hua.align
      have a2 : c0.val % 4096 = 0 := hca.align
      have ev := congrArg UScalar.val e
      rw [yv] at ev
      rcases h with ⟨h1', h2'⟩ | h
      · unfold TOffN at h2'; omega
      · unfold TL at h; omega
    · obtain ⟨q, len, hq, h1', h2'⟩ := J1.ipcPlace.buffer b h
      exact yobj q _ hq (by intro h'; cases h') b h1' h2' e
  have yN : ∀ b, Notif.NFoot N Z.T b → b ≠ yieldA c0 := by
    rintro b (⟨q, hq, h1', h2'⟩ | ⟨u, hu, h⟩) e
    · refine yobj q _ (J1.ipcPlace.notification q hq) (by intro h'; cases h') b h1' ?_ e
      simp only [ObjKindA.size]; omega
    · have hua := hP.n.tcb u hu
      have v4 : ∀ K : U64, K.val < 4096 → (wa u K).val = u.val + K.val := fun K hK => Notif.tfield_val hua hK
      have a1 : u.val % 4096 = 0 := hua.align
      have a2 : c0.val % 4096 = 0 := hca.align
      have ev := congrArg UScalar.val e
      rw [yv] at ev
      rcases h with h | h | h | h | h | h <;> rw [h] at ev
      · rw [stA_eq, v4 _ (by simp)] at ev; simp at ev; omega
      · rw [Notif.tBlockA_eq, v4 _ (by simp)] at ev; simp at ev; omega
      · rw [Notif.badgeRegA_eq, v4 _ (by simp)] at ev; simp at ev; omega
      · rw [Notif.prioA_eq', v4 _ (by simp)] at ev; simp at ev; omega
      · rw [Notif.nextEp_eq, v4 _ (by simp)] at ev; simp at ev; omega
      · rw [Notif.prevEp_eq, v4 _ (by simp)] at ev; simp at ev; omega
  have um : σq.machineState.underlyingMemory = σ1.machineState.underlyingMemory := F.2.2
  have epq : EpStateRel Z.T E Rp Bf (L.mem sq) σq :=
    J1.ep.frame hP.e (fun b hb hf => wq.mem_eq hb fun h =>
        h.elim (endpFootOffWrite J1.sr.toSchedSRN J1.ipcPlace hf) (yE b hf))
      ⟨fun q _ h => keepO q _ h (fun _ e => by cases e) (fun _ _ e => by cases e),
        fun q x h => ⟨x, keepO q _ h (fun _ e => by cases e) (fun _ _ e => by cases e), rfl⟩,
        fun q x h => by
          obtain ⟨w, hw, e⟩ := fwdT q x h
          exact ⟨w, hw, by rw [e], by rw [e], by rw [e], by rw [e], by rw [e]⟩,
        um⟩
  have ntq : NtfnStateRel N Z.T (L.mem sq) σq :=
    J1.ntfn.frame hP.n (fun b hb hf => wq.mem_eq hb fun h =>
        h.elim (notifFootOffMWrA J1.sr.toSchedSRN J1.ipcPlace.notification hf) (yN b hf))
      ⟨fun q _ h => keepO q _ h (fun _ e => by cases e) (fun _ _ e => by cases e),
        fun q x h => by
          obtain ⟨w, hw, e⟩ := fwdT q x h
          exact ⟨w, hw, by rw [e], by rw [e]; rfl, by rw [e]⟩⟩
  have rpq : ReplyStackRelA (L.mem sq) Rp Z.C σq (scNameA m) stack := by
    refine J1.reply.frame (fun r hr => ?_) (fun c _ y k h => ?_)
      (fun r _ x' h => ⟨x', backO _ _ h (fun _ e => by cases e) (fun _ _ e => by cases e), rfl⟩)
    · have hr3 := hP.e.rep r hr
      have one : ∀ O : U64, O.val = 8 ∨ O.val = 16 → L.mem sq (wa r O) = L.mem s1 (wa r O) := by
        intro O hO
        have hv : (wa r O).val = r.val + O.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine wq.mem_eq (by unfold Aligned; rw [hv]; omega) fun h => ?_
        rcases h with h | h
        · exact otherWordOffMWrA J1.sr.toSchedSRN (J1.ipcPlace.reply r hr) (by omega) (by omega) h
        · refine yobj r _ (J1.ipcPlace.reply r hr) (by intro h'; cases h') _ (by omega) ?_ h
          simp only [ObjKindA.size]; omega
      exact ⟨one _ (Or.inr (by simp [layout.reply.NEXT])), one _ (Or.inl (by simp [layout.reply.PREV]))⟩
    · obtain ⟨y', h', e⟩ := scF _ _ _ h
      exact ⟨y', k, h', e⟩
  have rvq : RunVcpuInv st Z.T sq := fun u hu h0 => by
    have e1 : L.mem sq (runVcpuA u) = L.mem s1 (runVcpuA u) := by
      unfold runVcpuA
      exact qk u hu 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have e2 : L.mem sq (Fl4ProofsA64.P1.stA u) = L.mem s1 (Fl4ProofsA64.P1.stA u) := by
      rw [Fl4ProofsA64.P1.stA_eq]
      exact qk u hu 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [e2]; exact J1.runVcpu u hu (e1 ▸ h0)
  have bqq : BlkQueuedA Z.T E N (L.mem sq) σq :=
    J1.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]
        exact qk u hu 3336#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      (fun u _ y h => by
        obtain ⟨z, hz, e⟩ := bwdT _ y h
        exact Or.inr ⟨z, hz, by rw [e]⟩)
      (fun q y h => keepO q _ h (fun _ e => by cases e) (fun _ _ e => by cases e))
      (fun q y h => keepO q _ h (fun _ e => by cases e) (fun _ _ e => by cases e))
  have tw : ∀ u ∈ Z.T, ∀ O : U64, O.val < 224 ∨ O.val = 3512 → O.val % 8 = 0 →
      L.mem sq (wa u O) = L.mem s1 (wa u O) :=
    fun u hu O h h8 => qk u hu O (by omega) h8 (by omega) (by omega) (by omega) (by omega) (by omega)
  have at_ : ∀ u ∈ Z.T, ∃ x, σ1.kheap (specPtr u) = some (.tcb x) := fun u hu => by
    obtain ⟨x, hx, -⟩ := J1.ntfn.tcb u hu
    exact ⟨x, hx⟩
  have bufCover : BufCover st Z.T Bf sq σq := by
    intro u hu y b sb v hy hb hl
    obtain ⟨x, hx⟩ := at_ u hu
    obtain ⟨y2, hy2, e⟩ := fwdT _ x hx
    rw [hy] at hy2
    cases hy2
    have hb0 : ipcBufOfA b x = some sb := by
      rw [e] at hb
      exact hb
    have hib : IbSame (L := L) s1 sq u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ibWordA_eq]; exact tw u hu _ (by simp) (by simp)
      · rw [sbWordA_eq]; exact tw u hu _ (by simp) (by simp)
      · rw [sbWordA8_eq]; exact tw u hu _ (by simp) (by simp)
    rw [lookup_ipc_buffer_sameA hib] at hl
    exact J1.bufCover u hu x b sb v hx hb0 hl
  have bufAl : UtBufAlA Z.T σq := fun u hu y hy => by
    obtain ⟨x, hx⟩ := at_ u hu
    obtain ⟨y2, hy2, e⟩ := fwdT _ x hx
    rw [hy] at hy2
    cases hy2
    rw [e]; exact J1.bufAl u hu x hx
  have idle : IdleNoFaultA m σq := fun c hc => by
    obtain ⟨x, hx, hf⟩ := J1.idleNoFault c hc
    obtain ⟨y, hy, e⟩ := fwdT _ x hx
    exact ⟨y, hy, by rw [e]; exact hf⟩
  -- the concrete program
  have htSc : obj.Sc.tcb st sc s = ok t := by rw [htd]; exact eq_of_spec_fd (P1.obj.Sc.tcb.spec s sc)
  have hct : sched.cur_thread st s = ok c0 := by rw [hc0d]; exact cur_thread_ok s
  have hyt := yieldTo_switch_concA (ar := ar) call hF1 eres hcur1 esw
  have hdec : syscall.decode_invocation st ar s a lbl len slot (capA st s slot) blk call don false buf extra =
      ok (.Ok (), sq, a) := by
    rw [hcap, decodeSc_programA, if_neg Bool.false_ne_true, hlbl,
      scDecodeYield_eqA htSc hstall hct ht0 hne hprio hy hst, hyt]
    simp only [bind_ok, uncurry_apply_pair]
  have blkq : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac sq := by
    have RSc := RS.cur
    have hsc0' : L.mem s1 (scA c0) = L.mem s (scA c0) := farT c0 hca 3464#u64 (by simp) (by simp) (fun _ => by simp)
    have hiq0' : L.mem s1 (inqA c0) = L.mem s (inqA c0) := farT c0 hca 3592#u64 (by simp) (by simp) (fun _ => by simp)
    have hcRun : Fl4ProofsA64.P1.Runnable (L.mem s1 (stA c0)) := by
      rw [hs1, L.mem_wr _ _ _ _ sA sA, if_pos rfl]
      exact Or.inr (Or.inl rfl)
    have q := schedcontext.yield_switches.blkY (st := st) s1 sc c0 (BXI.blk J1.sys.ent.bxi) hcH hcH0
      (by rw [hT1]; exact ht0) (by rw [hT1]; exact hne) hcRun (by rw [hsc0', hc0d]; exact RSc.2.1)
      (by rw [hsc0', hc0d]; exact RSc.2.2) (by rw [hiq0', hc0d]; exact RSc.1)
    rw [esw, WP.spec_ok] at q
    exact q.1
  obtain ⟨-, -, sysl, symL, -, userOK, j7⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := lbl)
    (by rw [hcap, hlbl]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, DecArmKQ3, DecArmDelQ,
      DecArmS1aC, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σq m
  have J2 := J1.of_stepFinA (Q := Q') (Rl := Z.R) (curOf := Z.curOf) (curScOf := Z.curScOf) wb F.1 F.2.1 Qk um
    (fun _ _ => rfl) (BlkOK.bxi blkq) sysl symL userOK j7 Hq.sched epq ntq rpq bufCover bufAl idle Hq.mcp Hq.links
    Lq.sinv Lq.sidle rvq bqq svq
  have B : Sched.BodyEndA σ σq m := by
    have ne : σ.curSc ≠ σ.curThread := fun e => by
      obtain ⟨y2, j2, h2⟩ := J.curInv.sc
      rw [e, hkc] at h2; cases h2
    have e1 : σ1.kheap σ.curSc = σ.kheap σ.curSc := by
      rw [hσ1]; simp [stUpdA, setObjA, Function.update_of_ne ne]
    have ne0 : σ.curSc ≠ specPtr c0 := by rw [← ccur, hσ1]; exact ne
    refine ⟨Sched.BodyOKA.ofEntry J (Or.inr (by rw [eqq])) (by rw [eqq, hσi, hσ1]; rfl) (by rw [eqq, hσi, hσ1]; rfl)
      (by rw [eqq, hσi, hσ1]; rfl) (by rw [eqq, hσi, hσ1]; rfl) (by rw [eqq, hσi, hσ1]; rfl)
      (by rw [eqq, hσi, hσ1]; rfl) (fun y' k h => ?_) (fun e => by rw [eqq] at e; cases e),
      by rw [eqq, hσi, hσ1]; rfl⟩
    rw [kqK, if_neg ne0] at h
    split at h
    · rename_i e
      cases h
      exact ⟨y0, by rw [← e1, e]; exact hkk, rfl, rfl, rfl⟩
    · exact ⟨y', by rw [← e1]; exact h, rfl, rfl, rfl⟩
  refine ⟨xc, σ1, σq, sq, hkc, hσ1, hsp, ?_, hdec, Q', Z.R, J2, B⟩
  rw [← hname]
  exact yieldTo_noReturn_specA hkk hf0 hres hspecSw

end

end

end Fl4ProofsA64.P3
