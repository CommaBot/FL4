/-
P3 (AArch64, delete hooks W4, SC finaliser): **the final SC cap's finalisation at the record, scheduler level**:
`finalise_cap_object` of a final SC cap refines the spec's five steps (`sched_context_unbind_all_tcbs`, `_ntfn`,
`_reply`, `_yield_from`, `_set_inactive`), `SchedSRA` and `SInvXA ∧ SIdleA ∧ SActA` hold after, and no switch is
pending. The rebuild of `JStage3TA` at the end state is not here.

Hypotheses at the cap: `hp` (a related SC), `hni` (not the current core's idle SC, the record's `ciSc`).
Premises: [P] `hA`, `hCs`, `hmax`, `htu`; [S] `h1`. New module.
-/
import Fl4ProofsA64.P3.DelScSpecA
import Fl4ProofsA64.P3.DelScStallA
import Fl4ProofsA64.P3.DelNtfnHookA
import Fl4ProofsA64.P3.ScYieldFrameA
import Fl4ProofsA64.P3.NtfnJoinA
import Fl4ProofsA64.P3.Stage3McsFrA
import Fl4ProofsA64.P3.Stage3PreemptTA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

private theorem scBindAssocA {α β γ : Type} (r : Result α) (f : α → Result β) (g : β → Result γ) :
    Std.bind (Std.bind r f) g = Std.bind r (fun x => Std.bind (f x) g) := by
  cases r with
  | ret x => simp only [bind_ok]
  | vis i k => simp only [bind_vis]; congr 1; funext y; cases i; exact PEmpty.elim y
  | div => simp only [bind_div]

/-- The spec fields the MCP, yield and state relations read: every TCB's state, MCP and yield target, and every SC's
yielder. -/
structure ScKeepYA (σ σ' : State Unit) : Prop where
  tcb : ∀ p x, σ.kheap p = some (.tcb x) → ∃ y, σ'.kheap p = some (.tcb y) ∧ y.tcbState = x.tcbState ∧
    y.tcbMcpriority = x.tcbMcpriority ∧ y.tcbYieldTo = x.tcbYieldTo
  sc : ∀ p x k, σ.kheap p = some (.schedContext x k) →
    ∃ y, σ'.kheap p = some (.schedContext y k) ∧ y.scYieldFrom = x.scYieldFrom

theorem ScKeepYA.refl (σ : State Unit) : ScKeepYA σ σ :=
  ⟨fun _ x h => ⟨x, h, rfl, rfl, rfl⟩, fun _ x _ h => ⟨x, h, rfl⟩⟩

theorem ScKeepYA.trans {σ1 σ2 σ3 : State Unit} (h1 : ScKeepYA σ1 σ2) (h2 : ScKeepYA σ2 σ3) : ScKeepYA σ1 σ3 := by
  refine ⟨fun p x h => ?_, fun p x k h => ?_⟩
  · obtain ⟨y, hy, a, b, c⟩ := h1.tcb p x h
    obtain ⟨z, hz, a', b', c'⟩ := h2.tcb p y hy
    exact ⟨z, hz, a'.trans a, b'.trans b, c'.trans c⟩
  · obtain ⟨y, hy, a⟩ := h1.sc p x k h
    obtain ⟨z, hz, a'⟩ := h2.sc p y k hy
    exact ⟨z, hz, a'.trans a⟩

/-- A notification replaced by a notification. -/
theorem ScKeepYA.updNtfn {σ : State Unit} {p : ObjRef} {x y : Notification}
    (h : σ.kheap p = some (.notification x)) : ScKeepYA σ (updKSc σ p (.notification y)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl⟩, fun q z k hz => ⟨z, ?_, rfl⟩⟩ <;>
    (have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
     rw [updKSc_kheap, Function.update_of_ne e]; exact hz)

/-- A reply replaced by a reply. -/
theorem ScKeepYA.updReply {σ : State Unit} {p : ObjRef} {x y : Reply}
    (h : σ.kheap p = some (.reply x)) : ScKeepYA σ (updKSc σ p (.reply y)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl⟩, fun q z k hz => ⟨z, ?_, rfl⟩⟩ <;>
    (have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
     rw [updKSc_kheap, Function.update_of_ne e]; exact hz)

/-- An SC replaced by one with the same yielder. -/
theorem ScKeepYA.updSc {σ : State Unit} {p : ObjRef} {x y : SchedContext} {k : Nat}
    (h : σ.kheap p = some (.schedContext x k)) (e : y.scYieldFrom = x.scYieldFrom) :
    ScKeepYA σ (updKSc σ p (.schedContext y k)) := by
  refine ⟨fun q z hz => ⟨z, ?_, rfl, rfl, rfl⟩, fun q z j hz => ?_⟩
  · have e : q ≠ p := fun e => by rw [e, h] at hz; cases hz
    rw [updKSc_kheap, Function.update_of_ne e]; exact hz
  · by_cases c : q = p
    · subst c; rw [h] at hz; cases hz
      exact ⟨y, by rw [updKSc_kheap, Function.update_self], e⟩
    · exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne c]; exact hz, rfl⟩

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} [J7PpA st J7] {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- An IPC word is not a TCB word. -/
theorem JStage3TA.ipc_ne_tcbA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {t K b : U64} (ht : t ∈ Z.T) (hK : K.val < 4096) (h : IpcObjWA N E Rp b) : wa t K ≠ b := by
  intro e
  have htH : H t = some .tcb := by
    have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
    exact this
  have hfit := (J.sr.core.tcbs t ht).fits
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp)
    ⟨by rw [← e, hv]; omega, by rw [← e, hv]; simp only [HKind.bits]; omega⟩ h

/-- A notification's `SC` word is read by no scheduler relation at a later state of the same SCs and TCBs. -/
theorem JStage3TA.nScSc_offRead_laterA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {Z' : XSetsA} (eT : Z'.T = Z.T) (eth : Z'.th = Z.th) {s1 : S} {σ1 : State Unit}
    (H1 : SchedSRA st Z' m κ s1 σ1) (kb : L.ksb s1 = L.ksb s) {p : U64} (hp : p ∈ N) :
    ¬ SReadA st Z' m s1 σ1 (nScSc p) := by
  have hna := J.iplaced.n.ntfn p hp
  have v : (nScSc p).val = p.val + 32 := by
    have e : nScSc p = Notif.nScA p := rfl
    rw [e, Notif.nScA_eq, Notif.nfield_val hna (by simp)]; simp
  have hw : IpcObjWA N E Rp (nScSc p) := Or.inl ⟨p, hp, by omega, by omega⟩
  have hks := J.ipc_ksA hw
  have hth : Z'.th p = some (.other 64) := by rw [eth]; exact J.ipcPlace.notification p hp
  have ksoff : ∀ o : U64, o.val < ksSizeA → nScSc p ≠ wa (L.ksb s1) o := by
    intro o ho e
    have hfit := J.sr.ksFit
    have hv : (wa (L.ksb s1) o).val = (L.ksb s).val + o.val := by
      rw [kb, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    rw [e, hv] at hks
    omega
  rintro (⟨c, hc, o, ho, e⟩ | e | e | ⟨t, ht, K, hK, e⟩ | h)
  · have := H1.node_in hc ho
    rw [← e, kb] at this
    omega
  · exact ksoff 8#u64 (by decide) e
  · exact ksoff 16#u64 (by decide) e
  · have k4 : K.val < 4096 := by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact J.ipc_ne_tcbA (eT ▸ ht) k4 hw e.symm
  · have := H1.scp.th_out h hth
    simp only [ObjKindA.size] at this
    omega

/-- **`EntryInvA3` across a step that re-establishes `BlkOK` at a new active SC set** (the SC finaliser deactivates
its SC: P1's `K7.fin_sc.blk`). -/
theorem JStage3TA.ent_stepAcA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {s' : S} {Ac' : Set U64} (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s))
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s') :
    EntryInvA3 st H Z.Cs OS U Ac' Pp Tb Lv s' := by
  have kb : L.ksb s' = L.ksb s := w.1
  have hvs : VsTyR st (L.ksb s') (PoolSet st Pp s') ∅ Tb Lv s' := by
    refine (utVsPt_keepA J.ent.vs kb fun b hb => ?_).1
    have vr := J.vsOk
    refine w.mem_eq (vr.al _ hb) ?_
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA vr hb h
  obtain ⟨b1, b2, b3, b4, b5⟩ := blk
  exact ⟨J.ent.heap, ⟨b1, b2, b3, b5, b4⟩, J.ent.os, J.ent.user.ksb kb, hvs, by rw [kb]; exact J.ent.ksw⟩

set_option maxHeartbeats 1600000 in
/-- **The final SC cap's finalisation at the scheduler level** (module docstring). -/
theorem JStage3TA.scFin_schedA
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    {p b : U64} (hp : p ∈ Z.C) (hni : specPtr p ≠ m.idleScOf m.curCore)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1) (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄) :
    objects.finalise_cap_object st ar s a (.SchedContext p b) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ r.2.2 = a ∧ ∃ σ1 σ2 σ3 σ4 σ5 Q R,
        ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (specPtr p) σ).1 ∧
        ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (specPtr p) σ1).1 ∧
        ((), σ3) ∈ (schedContextUnbindReply (Z := Unit) (specPtr p) σ2).1 ∧
        ((), σ4) ∈ (schedContextUnbindYieldFrom (Z := Unit) (specPtr p) σ3).1 ∧
        ((), σ5) ∈ (schedContextSetInactive (Z := Unit) (specPtr p) σ4).1 ∧
        SchedSRA st { Z with Q := Q, R := R } m κ r.2.1 σ5 ∧ LoopInvA σ5 m n ∧ NoSwA σ5 ∧ SchedFrameA σ σ5 ⦄ := by
  have hcc := J.curCore_lt hCs
  have hpS : p ∈ H.scs := by rw [J.scs]; exact hp
  have hp0 := J.scNZ p hp
  have hnm : scNameA m p = specPtr p := if_neg hni
  have hni' : scNameA m p ≠ idleScPtr := by rw [hnm]; exact J.sr.sch.scOff p hp hni
  have hniI : ¬ IdleScA m p := by
    rintro ⟨k, hk, e⟩
    have : k = m.curCore := by
      rw [h1] at hk hcc
      exact (Nat.lt_one_iff.1 hk).trans (Nat.lt_one_iff.1 hcc).symm
    exact hni (this ▸ e.symm)
  have L0 : LoopInvA σ m n := ⟨J.sinv, J.sidle, J.sact⟩
  obtain ⟨xs, ns, hk, hx⟩ := J.sr.scr.sc p hp
  have hbind : ∀ t, L.mem s (scTcbA p) = t → t ≠ 0#u64 →
      t ∈ Z.T ∧ L.mem s (scA t) = p ∧ L.mem s (affA t) = L.cpu s ∧
        smp.remote_tcb_stall st ar s a t = ok (s, a) := by
    intro t e h0
    have h0' : L.mem s (scTcbA p) ≠ 0#u64 := e ▸ h0
    have ht : t ∈ Z.T := by rw [← J.tcbs, ← e]; exact J.blkA.2.2.1.2.2.yt.1 p hpS h0'
    exact ⟨ht, e ▸ J.blkA.2.2.1.2.2.tsc p hpS hp0 h0', J.onCore_single hCs h1 ht, J.stall_singleA hCs h1 ht⟩
  have hna : L.mem s (scTcbA p) ≠ 0#u64 → L.actionW s ≠ L.mem s (scTcbA p) := by
    intro h0 e
    have ht := (hbind _ rfl h0).1
    refine J.noSwitch (specPtr (L.mem s (scTcbA p))) ?_
    rw [J.sr.sch.act, e]
    unfold actOfA
    rw [if_neg h0, if_neg]
    intro c
    have := (J.sr.core.tcbs _ ht).align
    rw [c] at this
    simp at this
  have hidle : L.mem s (scTcbA p) ≠ 0#u64 → L.idleW s ≠ L.mem s (scTcbA p) := by
    intro h0 e
    have hxT : xs.scTcb = some σ.idleThread := by
      rw [J.sr.sch.idle, e, ← optRefS_ne h0, scTcbA_eqSc]
      exact hx.tcb
    exact hni' (J.sidle.f5 _ xs ns hk hxT)
  have hst : StEqA Z.T (L.mem s) σ := by
    intro t ht x hxt
    obtain ⟨y, hy, rel⟩ := J.ep.tcb t ht
    rw [hxt] at hy; cases hy
    rw [← Notif.tsCode_eqA]; exact rel.st
  -- `unbind_all_tcbs`
  simp only [objects.finalise_cap_object, ↓reduceIte]
  refine WP.spec_bind (WP.spec_and (sc_unbind_all_tcbs_stA J.sr hst a hp hp0 hni' hbind)
    (K7.schedcontext.unbind_all_tcbs.blk (ar := ar) hA s a p J.blkA hpS hp0 hna hidle)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ea1, σ1, Q1, R1, sp1, H1, F1⟩, blk1⟩
  simp only [WP.uncurry'_pair] at blk1 ⊢
  obtain ⟨blk1, -, -, -, t1, -⟩ := blk1
  dsimp only at H1 F1
  have m1 : ((), σ1) ∈ (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p) σ).1 := by rw [sp1]; exact rfl
  have S1 := unbindAllTcbs_stepA L0 hk hni' m1
  -- `unbind_ntfn`
  obtain ⟨x1, n1, hk1, hx1⟩ := H1.scr.sc p hp
  have tc1 : x1.scTcb = none := by
    rw [hx1.tcb, ← scTcbA_eqSc, t1, optRefS_zero]
  have e40 : scNtfnA p = scWA p 40#u64 := by unfold scNtfnA scWA layout.sc.NTFN; rfl
  have step2 : schedcontext.unbind_ntfn st s1 p ⦃ s2 => ∃ σ2 x2,
      ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1).1 ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ s2 σ2 ∧
      σ2.kheap (scNameA m p) = some (.schedContext x2 n1) ∧ x2.scTcb = none ∧
      RefK σ1 σ2 ∧ ScKeepYA σ1 σ2 ∧
      (∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
        (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s2 (wa t K) = L.mem s1 (wa t K)) ∧
      L.ksb s2 = L.ksb s1 ∧ SSzA σ1 σ2 ⦄ := by
    by_cases h0 : L.mem s1 (scWA p 40#u64) = 0#u64
    · have ev : schedcontext.unbind_ntfn st s1 p ⦃ s2 => s2 = s1 ⦄ := by
        unfold schedcontext.unbind_ntfn
        refine WP.spec_bind (obj.Sc.is_null.spec _) ?_
        rintro _ rfl
        simp only [decide_eq_false hp0, Bool.false_eq_true, ↓reduceIte]
        refine WP.spec_bind (obj.Sc.ntfn.valA s1 p) ?_
        rintro _ rfl
        rw [h0, if_neg (by simp), WP.spec_ok]
      have hn : x1.scNtfn = none := by rw [hx1.ntfn, h0, optRefS_zero]
      have sp : schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1 = ({((), σ1)}, False) := by
        unfold schedContextUnbindNtfn getScObjRef
        rw [nd_bind_assocSc, nd_bind_oneSc (Sched.getSchedContext_eqA hk1), nd_pure_bindSc, hn]
        rfl
      refine WP.spec_mono ev ?_
      rintro s2 rfl
      exact ⟨σ1, x1, by rw [sp]; exact rfl, H1, hk1, tc1, RefK.refl _, ScKeepYA.refl _,
        fun _ _ _ _ _ _ => rfl, rfl, SSzA.refl _⟩
    · obtain ⟨q, eq⟩ : ∃ q, L.mem s1 (scWA p 40#u64) = q := ⟨_, rfl⟩
      have q0 : q ≠ 0#u64 := eq ▸ h0
      have qH : q ∈ H.ntfns := by
        rw [← eq, ← e40]; exact blk1.2.2.1.2.2.scn p hpS (by rw [e40]; exact h0)
      have qN : q ∈ N := J.ipcHeapCov.ntfn q qH
      have al : Aligned (nScSc q) := by
        have e : nScSc q = Notif.nScA q := rfl
        rw [e, Notif.nScA_eq]; exact Notif.nfield_aligned (J.iplaced.n.ntfn q qN) (by simp) (by simp)
      have hout : ¬ SReadA st { Z with Q := Q1, R := R1 } m s1 σ1 (nScSc q) :=
        J.nScSc_offRead_laterA (Z' := { Z with Q := Q1, R := R1 }) rfl rfl H1 F1.wr.1 qN
      obtain ⟨xn, hkn, -⟩ := J.ntfn.ntfn q qN
      have hkn1 : σ1.kheap (specPtr q) = some (.notification xn) :=
        F1.keep.obj _ _ hkn (fun _ _ e => by cases e) (fun _ e => by cases e)
      have hn : x1.scNtfn = some (specPtr q) := by rw [hx1.ntfn, eq, optRefS_ne q0]
      have sp := schedContextUnbindNtfn_someA hk1 hkn1 hn
      refine WP.spec_mono (sc_unbind_ntfn_someA H1 hp hp0 q0 al hout eq hkn1) ?_
      rintro s2 ⟨σ2, sp2, H2, -, w⟩
      have e2 : σ2 = scNtfnLinkStA σ1 (scNameA m p) (specPtr q) x1 n1 xn false := by
        have h : ((), σ2) ∈ (schedContextUnbindNtfn (Z := Unit) (scNameA m p) σ1).1 := by rw [sp2]; exact rfl
        rw [sp] at h
        exact (Prod.mk.inj h).2
      have ne : specPtr q ≠ scNameA m p := fun e => by rw [e, hk1] at hkn1; cases hkn1
      have mid : (updKSc σ1 (specPtr q) (.notification { xn with ntfnSc := none })).kheap (scNameA m p) =
          some (.schedContext x1 n1) := by rw [updKSc_kheap, Function.update_of_ne ne.symm]; exact hk1
      have at2 : σ2.kheap (scNameA m p) = some (.schedContext { x1 with scNtfn := none } n1) := by
        rw [e2]; unfold scNtfnLinkStA; rw [updKSc_kheap, Function.update_self]; rfl
      refine ⟨σ2, _, by rw [sp2]; exact rfl, H2, at2, tc1, e2 ▸ scNtfnUnlink_refKA hk1 hkn1 false, ?_, ?_, w.1, ?_⟩
      · rw [e2]
        exact (ScKeepYA.updNtfn hkn1).trans (ScKeepYA.updSc mid rfl)
      · intro t ht K hK h8 hne
        refine w.mem_eq (field_aligned (J.sr.core.tcbs t ht) hK h8) ?_
        rintro (h | h)
        · exact J.tcbWord_offMA ht hK hne (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl F1.sz F1.wr.1 h)
        · have v : (nScSc q).val = q.val + 32 := by
            have e : nScSc q = Notif.nScA q := rfl
            rw [e, Notif.nScA_eq, Notif.nfield_val (J.iplaced.n.ntfn q qN) (by simp)]; simp
          exact J.ipc_ne_tcbA ht hK (Or.inl ⟨q, qN, by omega, by omega⟩) h
      · rw [e2]
        intro r y k h
        unfold scNtfnLinkStA at h
        by_cases c : r = scNameA m p
        · subst c; rw [updKSc_kheap, Function.update_self] at h; cases h; exact ⟨x1, hk1⟩
        · rw [updKSc_kheap, Function.update_of_ne c, updKSc_kheap] at h
          by_cases d : r = specPtr q
          · subst d; rw [Function.update_self] at h; cases h
          · rw [Function.update_of_ne d] at h; exact ⟨y, h⟩
  refine WP.spec_bind (WP.spec_and step2 (K7.schedcontext.unbind_ntfn.blk s1 p blk1 fun _ => hpS)) ?_
  rintro s2 ⟨⟨σ2, x2, m2, H2, hk2, tc2, K2, Y2, w2, kb2, z2⟩, blk2, -⟩
  have L2 := S1.inv.refK K2
  -- `unbind_reply`
  have kb02 : L.ksb s2 = L.ksb s := kb2.trans F1.wr.1
  have z02 : SSzA σ σ2 := F1.sz.trans z2
  have rep : L.mem s2 (scReplyA p) ≠ 0#u64 → L.mem s2 (scReplyA p) ∈ Rp :=
    fun h => J.ipcHeapCov.reply _ (blk2.2.2.1.2.1.screp p hpS h)
  have hkr : ∀ R, x2.scReplies.head? = some R → ∃ xr, σ2.kheap R = some (.reply xr) := by
    intro R hR
    have e : x2.scReplies.head? = optRefS (L.mem s2 (scReplyA p)) := by
      obtain ⟨y, k, hy, rel⟩ := H2.scr.sc p hp
      rw [hk2] at hy; cases hy
      rw [scReplyA_eqS]; exact rel.reply
    rw [e] at hR
    by_cases h0 : L.mem s2 (scReplyA p) = 0#u64
    · rw [h0, optRefS_zero] at hR; cases hR
    · rw [optRefS_ne h0] at hR
      cases hR
      obtain ⟨xr, hr, -⟩ := J.ep.reply _ (rep h0)
      have hr1 := F1.keep.obj _ _ hr (fun _ _ e => by cases e) (fun _ e => by cases e)
      have K := K2.2 (specPtr (L.mem s2 (scReplyA p)))
      rw [hr1] at K
      generalize σ2.kheap (specPtr (L.mem s2 (scReplyA p))) = o at K ⊢
      cases K
      all_goals exact ⟨_, rfl⟩
  have hrw : L.mem s2 (scReplyA p) ≠ 0#u64 → Aligned (rNextA (L.mem s2 (scReplyA p))) ∧
      ¬ SReadA st { Z with Q := Q1, R := R1 } m s2 σ2 (rNextA (L.mem s2 (scReplyA p))) ∧
      IpcObjWA N E Rp (rNextA (L.mem s2 (scReplyA p))) := by
    intro h0
    have hr := rep h0
    obtain ⟨r32, -, rfit⟩ := J.iplaced.e.rep _ hr
    have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
    have v : (rNextA (L.mem s2 (scReplyA p))).val = (L.mem s2 (scReplyA p)).val + 16 := by
      have e : rNextA (L.mem s2 (scReplyA p)) = wa (L.mem s2 (scReplyA p)) layout.reply.NEXT := by
        unfold rNextA; rfl
      rw [e, wa_valm, n16]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by unfold Aligned; rw [v]; omega, ?_, Or.inr (Or.inr ⟨_, hr, by omega, by omega⟩)⟩
    exact (replyWordOffSchedA H2.toSchedSRN J.ipcPlace hr (by omega) (by omega)).1
  refine WP.spec_bind (sc_unbind_replyA H2 hp hp0 (fun x k h R hR => by
    rw [hk2] at h; cases h; exact hkr R hR) (fun h => ⟨(hrw h).1, (hrw h).2.1⟩)) ?_
  rintro s3 ⟨x, k, hx2, sp3, H3, w3, z3⟩
  rw [hk2] at hx2; cases hx2
  have L3 := scUnbRep_invA L2 hk2 hni' hkr
  obtain ⟨x3, hk3, tc3, Y3⟩ : ∃ x3, (unbRepStA σ2 (scNameA m p) x2 n1).kheap (scNameA m p) =
      some (.schedContext x3 n1) ∧ x3.scTcb = none ∧ ScKeepYA σ2 (unbRepStA σ2 (scNameA m p) x2 n1) := by
    cases hl : x2.scReplies with
    | nil => rw [unbRepStA_nil hl]; exact ⟨x2, hk2, tc2, ScKeepYA.refl _⟩
    | cons R l =>
      obtain ⟨xr, hr⟩ := hkr R (by rw [hl]; rfl)
      have ne : scNameA m p ≠ R := fun e => by rw [e, hr] at hk2; cases hk2
      rw [unbRepStA_cons hl, rscA_of hr]
      have mid : (updKSc σ2 R (.reply { xr with replySc := none })).kheap (scNameA m p) =
          some (.schedContext x2 n1) := by rw [updKSc_kheap, Function.update_of_ne ne]; exact hk2
      refine ⟨{ x2 with scReplies := [] }, by unfold repStA; rw [updKSc_kheap, Function.update_self], tc2, ?_⟩
      exact (ScKeepYA.updReply hr).trans (ScKeepYA.updSc mid rfl)
  generalize unbRepStA σ2 (scNameA m p) x2 n1 = σ3 at sp3 H3 z3 L3 hk3 Y3
  -- the relations of the yield step, back from the start
  have Y1 : ScKeepYA σ σ1 := ⟨fun q z h => by
    obtain ⟨y, hy, o, rfl⟩ := F1.keep.tcb q z h
    exact ⟨_, hy, rfl, rfl, rfl⟩, S1.sc⟩
  have Y03 : ScKeepYA σ σ3 := Y1.trans (Y2.trans Y3)
  have words : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s3 (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK h8 hne
    have al := field_aligned (J.sr.core.tcbs t ht) hK h8
    have a1 : L.mem s1 (wa t K) = L.mem s (wa t K) := F1.wr.mem_eq al (J.tcbWord_offMA ht hK hne)
    have a3 : L.mem s3 (wa t K) = L.mem s2 (wa t K) := by
      refine w3.mem_eq al ?_
      rintro (h | ⟨h0, h⟩)
      · exact J.tcbWord_offMA ht hK hne
          (mwr_back (Z := Z) (Z' := { Z with Q := Q1, R := R1 }) rfl rfl z02 kb02 h)
      · exact J.ipc_ne_tcbA ht hK (hrw h0).2.2 h
    rw [a3, w2 t ht K hK h8 hne, a1]
  have hst3 : StEqA Z.T (L.mem s3) σ3 := by
    intro t ht z hz
    obtain ⟨z0, hz0, -⟩ := J.sr.sch.tcb t ht
    obtain ⟨y, hy, es, -⟩ := Y03.tcb _ _ hz0
    rw [hz] at hy; cases hy
    have e : stA t = wa t 3328#u64 := by rw [stA_eq]
    rw [e, words t ht 3328#u64 (by simp) (by simp) (by simp), ← e, es]
    exact hst t ht z0 hz0
  obtain ⟨M3, R3⟩ := yieldFrameA (mem' := L.mem s3) (σ' := σ3) J.mcp J.yieldRel
    (fun t ht => words t ht 3440#u64 (by simp) (by simp) (by simp))
    (fun t ht => words t ht 3472#u64 (by simp) (by simp) (by simp))
    (fun t _ z hz => by
      obtain ⟨y, hy, -, b, c⟩ := Y03.tcb _ _ hz
      exact ⟨y, hy, b, c⟩)
    (fun c hc => by
      obtain ⟨z, k, hz, -⟩ := J.sr.scr.sc c hc
      obtain ⟨y, hy, e⟩ := Y03.sc _ _ _ hz
      exact ⟨z, k, y, hz, hy, e⟩)
  -- `unbind_yield_from`
  have hyw : x3.scYieldFrom = optRefS (L.mem s3 (scYieldFromA p)) := by
    obtain ⟨y, k, hy, rel⟩ := H3.scr.sc p hp
    rw [hk3] at hy; cases hy
    have e : scYieldFromA p = scWA p 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
    rw [e]; exact rel.yieldFrom
  refine WP.spec_bind (obj.Sc.yield_from.val s3 p) ?_
  intro i ei
  have ei' : i = L.mem s3 (scYieldFromA p) := by
    rw [ei]
  refine WP.spec_bind (obj.Tcb.is_null.spec i) ?_
  intro bb ebb
  have step4 : (if bb = true then ok (s3, a1) else schedcontext.complete_yield_to st ar s3 a1 i) ⦃ r => ∃ σ4 x4,
      ((), σ4) ∈ (schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3).1 ∧
      SchedSRA st { Z with Q := Q1, R := R1 } m κ r.1 σ4 ∧
      σ4.kheap (scNameA m p) = some (.schedContext x4 n1) ∧ x4.scTcb = none ∧ RefK σ3 σ4 ∧ r.2 = a1 ⦄ := by
    subst ebb
    by_cases h0 : i = 0#u64
    · rw [if_pos (by simpa using h0), WP.spec_ok]
      have hn : x3.scYieldFrom = none := by rw [hyw, ← ei', h0, optRefS_zero]
      have sp : schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3 = ({((), σ3)}, False) := by
        unfold schedContextUnbindYieldFrom
        rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk3), hn]
        rfl
      exact ⟨σ3, x3, by rw [sp]; exact rfl, H3, hk3, tc3, RefK.refl _, rfl⟩
    · rw [if_neg (by simpa using h0)]
      have hyf : x3.scYieldFrom = some (specPtr i) := by rw [hyw, ← ei', optRefS_ne h0]
      refine WP.spec_mono (yield_complete_liveWithA H3 hst3 M3 R3 a1 hp J.scNZ h0 ei'.symm maxTicksToUs ticksToUs
        hmax (htu a1)) ?_
      rintro r ⟨ea4, σ4, -, H4, -, -, -, -, -, -, -, scs, -, ev⟩
      rw [completeYieldToWith_eq_l4v] at ev
      have sp : schedContextUnbindYieldFrom (Z := Unit) (scNameA m p) σ3 = ({((), σ4)}, False) := by
        unfold schedContextUnbindYieldFrom
        rw [nd_bind_oneSc (Sched.getSchedContext_eqA hk3), hyf]
        exact ev
      obtain ⟨y4, hy4, et, -⟩ := scs x3 n1 hk3
      obtain ⟨t, ht, e, hw⟩ := R3.frm p hp x3 n1 hk3 _ hyf
      have : t = i := specPtr_inj e
      subst this
      obtain ⟨z, hz, hzy⟩ := R3.tcb t ht
      have hzy' : z.tcbYieldTo = some (scNameA m p) := by
        rw [hzy, hw]; simp [optScA, hp0, scNameA_eq]
      exact ⟨σ4, y4, by rw [sp]; exact rfl, H4, hy4, et.trans tc3,
        completeYieldTo_refKA hz hzy' hk3 (r := ((), σ4)) (by rw [ev]; exact rfl), ea4⟩
  refine WP.spec_bind step4 ?_
  rintro ⟨s4, a2⟩ ⟨σ4, x4, m4, H4, hk4, tc4, K4, ea2⟩
  simp only [WP.uncurry'_pair, uncurry_apply_pair]
  have L4 := L3.1.refK K4
  -- `set_inactive`
  have inact := sc_set_inactiveA H4 hp hniI (fun x k h => by
    rw [hk4] at h; cases h; exact tc4)
  have assoc : ∀ f : S → Result ((capability.Cap × capability.Cap) × S × A),
      (do
        let s5 ← obj.Sc.set_refill_max st p s4 0#u64
        let s6 ← obj.Sc.set_sporadic st p s5 0#u64
        f s6) = ((do
        let s5 ← obj.Sc.set_refill_max st p s4 0#u64
        obj.Sc.set_sporadic st p s5 0#u64) >>= f) := fun f => (scBindAssocA _ _ _).symm
  rw [assoc]
  refine WP.spec_bind inact ?_
  rintro s6 ⟨x, k, hx4, sp5, H5, -⟩
  rw [hk4] at hx4; cases hx4
  have F5 : SchedFrameA σ (updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)) := by
    have f1 : SchedFrameA σ σ1 :=
      (inferInstance : SPresInst (schedContextUnbindAllTcbs (Z := Unit) (scNameA m p))).pres σ ((), σ1) m1
    have f2 : SchedFrameA σ1 σ2 :=
      (inferInstance : SPresInst (schedContextUnbindNtfn (Z := Unit) (scNameA m p))).pres σ1 ((), σ2) m2
    have f3 : SchedFrameA σ2 σ3 :=
      (inferInstance : SPresInst (schedContextUnbindReply (Z := Unit) (scNameA m p))).pres σ2 ((), σ3)
        (by rw [sp3]; exact rfl)
    have u4 : SPresA (schedContextUnbindYieldFrom (Z := Unit) (scNameA m p)) := by
      unfold schedContextUnbindYieldFrom; spres
    have u5 : SPresA (schedContextSetInactive (Z := Unit) (scNameA m p)) := by
      unfold schedContextSetInactive; spres
    have f4 : SchedFrameA σ3 σ4 := u4 σ3 ((), σ4) m4
    have f5 := u5 σ4 ((), updKSc σ4 (scNameA m p) (.schedContext (inactScA x4) n1)) (by rw [sp5]; exact rfl)
    exact PreO.trans f1 (PreO.trans f2 (PreO.trans f3 (PreO.trans f4 f5)))
  refine (WP.spec_ok _).2 ⟨rfl, ea2.trans ea1, σ1, σ2, σ3, σ4, _, Q1, R1, ?_, ?_, ?_, ?_, ?_, H5, L4.inactScA hk4,
    ?_, F5⟩
  · rw [← hnm]; exact m1
  · rw [← hnm]; exact m2
  · rw [← hnm, sp3]; exact rfl
  · rw [← hnm]; exact m4
  · rw [← hnm, sp5]; exact rfl
  · intro u c
    have n1' : NoSwA σ1 := S1.ns J.noSwitch
    have e2 : σ2.schedulerAction = σ1.schedulerAction := by rw [K2.1]
    have e4 : σ4.schedulerAction = σ3.schedulerAction := by rw [K4.1]
    exact n1' u (by rw [← e2, ← L3.2, ← e4]; exact c)

end

end

end Fl4ProofsA64.P3
