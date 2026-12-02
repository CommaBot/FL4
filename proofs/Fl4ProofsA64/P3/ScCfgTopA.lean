import Fl4ProofsA64.P3.ScCfgDecodeA
import Fl4ProofsA64.P3.ScCfgRunA
import Fl4ProofsA64.P3.ScYieldRunA
import Fl4ProofsA64.P3.ScIdleA

/-!
ConfigureFlags at the scheduling-control decoder, including its Restart
write and the subsequent invocation. The [J] cap facts tie the decoded
object, its size, and an optional reciprocal owner to the scheduler view.
[S] The scheduling-control cap selects this core and the optional owner's
stall is inert at the point of the call. [P] The timer agrees with Ext.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

private theorem cfgRestartTimingA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ σ' : State Unit}
    (H : SchedSRA st Z m κ s σ) (I : CurInvA σ) (O : OffOKA σ) (R : OffReadyA σ) (Ac : ActIdleA σ)
    {t : ObjRef} {x : Tcb} (ht : σ.curThread = t) (hk : σ.kheap t = some (.tcb x))
    (hr : runnable x.tcbState = true)
    (h : setThreadState (Z := Unit) t .restart σ = ({((), σ')}, False)) :
    σ' = updKSc σ t (.tcb { x with tcbState := .restart }) ∧
    CurInvA σ' ∧ OffOKA σ' ∧ OffReadyA σ' ∧ ActIdleA σ' := by
  let τ := updKSc σ t (.tcb { x with tcbState := .restart })
  have keep (q : ObjRef) (hq : q ≠ t) : τ.kheap q = σ.kheap q := by
    rw [show τ.kheap = _ from updKSc_kheap _ _ _, Function.update_of_ne hq]
  obtain ⟨xt, hkt, hxb, -⟩ := I.tcb
  rw [ht, hk] at hkt
  cases hkt
  obtain ⟨y, n, hy⟩ := I.sc
  have hsct : σ.curSc ≠ t := fun e => by rw [e, hk] at hy; cases hy
  obtain ⟨idle, hIdle, hiB, hiS, hiR⟩ := Ac.2
  have hit : σ.idleThread ≠ t := by
    intro e
    rw [e, hk] at hIdle
    cases hIdle
    rw [hiS] at hr
    cases hr
  have hci : σ.curSc ≠ idleScPtr := by
    intro e
    obtain ⟨z, j, hz, hzo⟩ := H.inv.back _ _ _ hIdle hiB
    obtain ⟨z', j', hz', hzo'⟩ := H.inv.back _ _ _ hk hxb
    rw [e, hz] at hz'
    cases hz'
    exact hit (Option.some.inj (hzo.symm.trans hzo'))
  have ha := I.active hci _ _ hy
  have hτ := cfgSchedulableA (σ := τ) (updKSc_same _ _ _) hxb ((keep _ hsct).trans hy)
    (by rfl) ha (by change t ∉ σ.releaseQueue; rw [← ht]; exact I.notRel)
  have eq : σ' = τ := by
    rw [yieldSetStateSpecA hk] at h
    have e := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst h))).2
    exact e.symm.trans (stsActA_eq_self (fun a => a.2.2 hτ))
  refine ⟨eq, ?_⟩
  rw [eq]
  have hSC (z j) (h : τ.kheap τ.curSc = some (.schedContext z j)) :
      σ.kheap σ.curSc = some (.schedContext z j) := by simpa only [show τ.curSc = σ.curSc from rfl, keep _ hsct] using h
  refine ⟨⟨⟨{ x with tcbState := .restart }, by rw [show τ.curThread = σ.curThread from rfl, ht]; exact updKSc_same _ _ _,
    hxb, rfl⟩, ⟨y, n, (keep _ hsct).trans hy⟩, fun e z j hz => I.active e z j (hSC z j hz), I.notRel⟩,
    O.congr rfl rfl rfl (keep _ hsct), fun z j hz => R z j (hSC z j hz), ?_, ?_⟩
  · intro u hu
    by_cases eu : u = t
    · simpa only [eu] using hτ
    · have hOld := Ac.1 u hu
      obtain ⟨z, p, hz, hb, -, -⟩ := H.actReady u hu hOld
      obtain ⟨sc, j, hsc, -⟩ := H.inv.back u z p hz hb
      have hpt : p ≠ t := fun e => by rw [e, hk] at hsc; cases hsc
      have runs := schedulable_partsA hOld
      have act : scActive sc = true := by
        unfold schedulable at hOld
        simp only [decide_eq_true_eq] at hOld
        simpa [tcbsOfKh, scsOfKh, optPred, optMap, tcbOf, scOf, hz, hb, hsc] using hOld.2.1
      exact cfgSchedulableA ((keep _ eu).trans hz) hb ((keep _ hpt).trans hsc) (runs.1 _ hz) act runs.2
  · exact ⟨idle, (keep _ hit).trans hIdle, hiB, hiS, hiR⟩

/-- [J] The passed scheduling-context cap names a placed nonidle SC
of the decoded size, with the reverse link to a placed local owner. -/
structure CfgCapTargetA (Z : XSetsA) (m : McState) (s : S) (σ : State Unit) (p sb : U64) : Prop where
  mem : p ∈ Z.C
  nonzero : p ≠ 0#u64
  notIdle : NotIdleScA m (scNameA m p)
  size : ∃ x n, σ.kheap (scNameA m p) = some (.schedContext x n) ∧ sb.val = n + minSchedContextBits
  owner : ∀ t, L.mem s (scTcbA p) = t → t ≠ 0#u64 →
    t ∈ Z.T ∧ L.mem s (affA t) = L.cpu s ∧ L.mem s (scCoreA p) = L.cpu s ∧
    (∀ x, σ.kheap (specPtr t) = some (.tcb x) → x.tcbSchedContext = some (scNameA m p))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem cfg_decode_localA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : YieldQueueRelA (st := st) Z m κ s σ)
    (I : CurInvA σ) (O : OffOKA σ) (R : OffReadyA σ) (Ac : ActIdleA σ)
    (a : A) (hT : ScCfgTimeAgreeA ar a) (hAgree : fl4MinBudget = MIN_BUDGET)
    (lbl : U64) (slbl : Data)
    (hlbl : genInvocationType slbl = .schedControlConfigureFlags ↔ lbl = fl4_abi.label.SchedControlConfigureFlags)
    (cpu length buf ct : U64) (hcpu : cpu = L.cpu s) (hct : sched.cur_thread st s = ok ct)
    (hctT : ct ∈ Z.T)
    (hr : ∀ x, σ.kheap (specPtr ct) = some (.tcb x) → runnable x.tcbState = true)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s ct buf i = ok x)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize extra 0#usize = ok x0)
    (excaps : List Cap) (hex : ExtraRelA Z.th (L.mem s) x0 excaps)
    (hsb : x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb → sb.val < 64)
    (hCap : x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb →
      CfgCapTargetA (st := st) Z m s σ p sb)
    (hStall : ∀ s1, sched.set_thread_state st s ct sched.TS_RESTART = ok s1 →
      x0 ≠ 0#u64 → ∀ p sb, capAtA (L.mem s) x0 = .SchedContext p sb →
      ∀ t, L.mem s1 (scTcbA p) = t → t ≠ 0#u64 → smp.remote_tcb_stall st ar s1 a t = ok (s1, a)) :
    schedcontext.decode_sched_control st ar s a lbl cpu length buf extra ⦃ res =>
      ScCfgPostA σ (decodeFl4SchedControlInvocation (Z := Unit) slbl (args.map UScalar.bv) excaps) s a
        (fun inv r => r.1 = .Ok () ∧ r.2.2 = a ∧ ∃ σ1 τ p Q' R',
          setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
          invokeFl4SchedControlConfigureFlags inv σ1 = ({((), τ)}, False) ∧
          YieldQueueRelA (st := st) {Z with Q := Q', R := R'} m (Function.update κ p cpu) r.2.1 τ ∧
          CurInvA τ ∧ OffOKA τ ∧ OffReadyA τ ∧ ActIdleA τ ∧
          WritesIn st s r.2.1 (fun b => MWrA (st := st) Z m σ s b ∨ b = stA ct)) res ⦄ := by
  refine cfg_decode_sched_controlA Z.th s a hT σ lbl slbl hlbl cpu length buf ct hct args hlen hargs extra x0 hx0
    excaps hex hsb _ ?_
  intro p sb bu pu er bd fl budget period hX hC _ _ _ _ _ hBu hPe hMb hBp hRef
  obtain ⟨Hc, hp0, hni, ⟨y, n, hk, hSz⟩, hOwner⟩ := hCap hX p sb hC
  have hCT : σ.curThread = specPtr ct := H.sched.sch.curThread.trans
    (congrArg specPtr (ok_inj_ff ((eq_of_spec_fd (sched.cur_thread.spec s)).symm.trans hct)))
  obtain ⟨x, hkT, -⟩ := H.sched.sch.tcb ct hctT
  have htS : sched.TS_RESTART.val = tsCodeA .restart := by rw [ts_vals.2.1]; rfl
  let num := core.num.U64.wrapping_add er sporadic.MIN_REFILLS
  have sb64 := hsb hX p sb hC
  have maxEq : Fl4SpecA64.maxNumRefills sb.val = absMax sb.val := by
    unfold absMax Fl4SpecA64.maxNumRefills Fl4SpecA64.sizeofSchedContextT Fl4SpecA64.wordSize Fl4SpecA64.refillSizeBytes
    rw [if_neg (by omega)]
  have maxBound : absMax sb.val < 2 ^ 64 := by
    unfold absMax
    rw [if_neg (by omega)]
    have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) sb64
    omega
  have vNum : num.val = er.val + 2 := by
    have v2 : sporadic.MIN_REFILLS.val = 2 := by unfold sporadic.MIN_REFILLS; rfl
    rw [maxEq] at hRef
    unfold num
    rw [wadd_val (by rw [v2]; omega), v2]
  have hNumMax : num.val ≤ absMax (n + minSchedContextBits) := by rw [vNum, ← hSz, ← maxEq]; exact hRef
  have hNumMin : 2 ≤ num.val := by rw [vNum]; omega
  -- Retain the successful result equation to discharge the concrete no-stall condition.
  have Step :
      sched.set_thread_state st s ct sched.TS_RESTART ⦃ s1 =>
        (sched.set_thread_state st s ct sched.TS_RESTART = ok s1) ∧ ∃ σ1,
          setThreadState (Z := Unit) (specPtr ct) .restart σ = ({((), σ1)}, False) ∧
          YieldQueueRelA (st := st) Z m κ s1 σ1 ∧ SSzA σ σ1 ∧
          WritesIn st s s1 (fun b => SWrA (st := st) Z s b ∨ b = stA ct) ⦄ := by
    obtain ⟨s1, eq, σ1, e1, H1, -, -, -, sz, w⟩ := spec_existsA
      (yieldRunnableA H hctT hkT (hr _ hkT) (ts := .restart) rfl htS)
    rw [eq, WP.spec_ok]
    exact ⟨rfl, σ1, e1, H1, sz, w⟩
  refine WP.spec_bind Step ?_
  rintro s1 ⟨es1, σ1, e1, H1, sz, w⟩
  obtain ⟨eq, I1, O1, R1, Ac1⟩ := cfgRestartTimingA H.sched I O R Ac hCT hkT (hr _ hkT) e1
  have hkp : scNameA m p ≠ specPtr ct := fun e => by rw [e, hkT] at hk; cases hk
  have hk1 : σ1.kheap (scNameA m p) = some (.schedContext y n) := by
    rwa [eq, updKSc_kheap, Function.update_of_ne hkp]
  have pcpu : cpu = L.cpu s1 := hcpu.trans w.2.1.symm
  have hLoc : CfgOwnerLocalA (st := st) (ar := ar) Z m s1 a σ1 p := by
    intro hn
    let t := L.mem s1 (scTcbA p)
    change t ≠ 0#u64 at hn
    have hWord : L.mem s (scTcbA p) = t := by
      obtain ⟨y0, n0, e0, Rel0⟩ := H.sched.scr.sc p Hc
      obtain ⟨y1, n1, e1, Rel1⟩ := H1.sched.scr.sc p Hc
      rw [hk] at e0; cases e0
      rw [hk1] at e1; cases e1
      have e : optRefS (L.mem s (scTcbA p)) = optRefS t := by
        rw [scTcbA_eqSc, ← Rel0.tcb]
        simpa only [t, scTcbA_eqSc] using Rel1.tcb
      by_cases nz : L.mem s (scTcbA p) = 0#u64
      · rw [nz, optRefS_zero, optRefS_ne hn] at e; cases e
      · rw [optRefS_ne nz, optRefS_ne hn] at e
        exact specPtr_inj (Option.some.inj e)
    obtain ⟨ht, hon, co, hb⟩ := hOwner t hWord hn
    refine ⟨ht, ?_, ?_, ?_, hStall s1 es1 hX p sb hC t rfl hn⟩
    · rw [w.2.1, ← hon]
      exact UScalar.eq_of_val_eq (Option.some.inj ((H1.sched.sch.aff t ht).symm.trans (H.sched.sch.aff t ht)))
    · rw [H1.sched.scCore _ Hc, ← H.sched.scCore _ Hc, co, w.2.1]
    · intro z hz
      change σ1.kheap (specPtr t) = some (.tcb z) at hz
      by_cases e : t = ct
      · rw [e, eq, updKSc_same] at hz
        cases hz
        exact hb x (by rw [e]; exact hkT)
      · rw [eq, updKSc_kheap, Function.update_of_ne (fun f => e (specPtr_inj f))] at hz
        exact hb z hz
  refine WP.spec_bind (cfg_configure_flagsA H1.sched H1.states H1.mcp H1.links I1 O1 R1 Ac1 a hAgree hT
    Hc hp0 pcpu hni hLoc hk1 budget period num bd fl hMb hBp hNumMin hNumMax) ?_
  rintro ⟨s2, a2⟩ ⟨ea, τ, Q', R', e, H2, St2, M2, Y2, I2, O2, R2, Ac2, W2⟩
  simp only [uncurry_apply_pair, WP.spec_ok]
  have ec := scNameA_eq_of_notIdle hni
  refine ⟨True.intro, ea, σ1, τ, p, Q', R', e1, ?_, ⟨H2, St2, M2, Y2⟩, I2, O2, R2, Ac2, ?_⟩
  · simpa only [ec, hBu, hPe, vNum] using e
  · refine (w.trans W2.wr).mono fun b e => ?_
    rcases e with (e | e) | e
    · exact Or.inl (Or.inr e)
    · exact Or.inr e
    · exact Or.inl (mwr_back rfl rfl sz w.1 e)

end

end Fl4ProofsA64.P3.Sched
