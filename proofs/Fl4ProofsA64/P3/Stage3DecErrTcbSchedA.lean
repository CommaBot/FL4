/-
P3 (aarch64, A64-P3 Lift 1b, part C2): **decoder errors of SetSchedParams**. Every FL4 `Err` other than `Preempted`
precedes the caller's Restart.

[J] (record facts, discharged in the group top) `hk`/`hks`/`hbl` the target's spec TCB, `hSc` the SC of an extra SC
cap, `hth`/`hM` the MCP relation, `hcur`. P0 `ArchTotal`. [S] `hst`. New module.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbHighA
import Fl4ProofsA64.P3.TcbInvokeSchedSelectA
import Fl4ProofsA64.P3.ScBindTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.ReplyErr
open fl4_core_a64 Fl4ProofsA64.P0 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P2.PathObl Fl4ProofsA64.P3
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

theorem run_ret_bindA {α β σ ε : Type} (a : α) (f : α → Fl4Spec.NonDetE σ ε β) :
    ((pure a : Fl4Spec.NonDetE σ ε α) >>= f) = f a := ndE_pure_bindD a f

theorem getScObjRef_eqTcbA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {z : Fl4SpecA64.SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext z n)) :
    getScObjRef (Z := Unit) Fl4SpecA64.SchedContext.scTcb p σ = ({(z.scTcb, σ)}, False) := by
  unfold getScObjRef
  rw [nd_bind_oneSc (getSchedContext_eqA hk)]
  rfl

theorem isBlocked_eqTcbA {σ : Fl4SpecA64.State Unit} {p : Fl4SpecA64.ObjRef} {u : Fl4SpecA64.Tcb}
    (hk : σ.kheap p = some (.tcb u)) :
    isBlocked (Z := Unit) p σ = ({(ipcQueuedThreadState u.tcbState, σ)}, False) := by
  have h : getThreadState (Z := Unit) p σ = ({(u.tcbState, σ)}, False) := threadGet_eqSc _ hk
  unfold isBlocked Fl4Spec.NonDet.liftM
  show (getThreadState (Z := Unit) p >>= fun x => pure (ipcQueuedThreadState x)) σ = _
  rw [nd_bind_oneSc h]
  rfl

theorem isBlockedWordA {S : Type} {st : machine.Store S} [L : LawfulStore st] {s : S} {t : U64}
    {ts : Fl4SpecA64.ThreadState} (hst : (L.mem s (stA t)).val = tsCodeA ts) :
    sched.is_blocked st s t = ok (ipcQueuedThreadState ts) := by
  unfold sched.is_blocked
  rw [eq_of_spec_fd (obj.Tcb.state.spec s t), bind_ok]
  have e : ∀ k : U64, L.mem s (stA t) = k ↔ tsCodeA ts = k.val :=
    fun k => ⟨fun h => h ▸ hst.symm, fun h => UScalar.eq_of_val_eq (hst.trans h)⟩
  have e5 : sched.TS_BLOCKED_ON_REPLY = 5#u64 := by unfold sched.TS_BLOCKED_ON_REPLY; rfl
  obtain ⟨-, -, h3, h4, h6⟩ := ts_vals
  simp only [e, h3, h4, h6, e5]
  cases ts <;> simp [tsCodeA, ipcQueuedThreadState]

/-- The SC facts SetSchedParams reads of the extra SC cap `p`. -/
structure TcbScViewA {S : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (σ : Fl4SpecA64.State Unit)
    (m : Fl4SpecA64.McState) (p : U64) : Prop where
  ne0 : p ≠ 0#u64
  nm : scRenA m p = specPtr p
  ren : ∀ q : U64, q ≠ 0#u64 → scRenA m q = specPtr p → q = p
  obj : ∃ z n, σ.kheap (specPtr p) = some (.schedContext z n) ∧ z.scTcb = optRefS (L.mem s (scTcbA p)) ∧
    sporadic.sc_released st s p = ok (scReleased σ.curTime z) ∧
    getScReleased (Z := Unit) (specPtr p) σ = ({(scReleased σ.curTime z, σ)}, False)

section
open Fl4SpecA64

private theorem tcbGetReleasedA {σ : State Unit} {p : ObjRef} {x : SchedContext} {n : Nat}
    (hk : σ.kheap p = some (.schedContext x n)) (hne : scActive x = true → x.scRefills ≠ []) :
    getScReleased (Z := Unit) p σ = ({(scReleased σ.curTime x, σ)}, False) := by
  have hr : scActive x = true → readScRefillReady (Z := Unit) p σ = some (refillReady σ.curTime (refillHd x)) := by
    intro ha
    show Option.bind (readRefillHead p σ) (fun h => Option.bind (Lookup.asks (fun s : State Unit => s.curTime) σ)
      (fun ct => Lookup.oreturn (refillReady ct h) σ)) = _
    rw [readRefillHead_eqA hk (hne ha)]; rfl
  have ha : readScActive (Z := Unit) p σ = some (scActive x) := by
    show Option.bind (readSchedContext p σ) (fun sc => Lookup.oreturn (scActive sc) σ) = _
    rw [readSchedContext_eqA hk]; rfl
  have e : readScReleased (Z := Unit) p σ = some (scReleased σ.curTime x) := by
    show Option.bind (readScActive p σ) (fun a => (if a then readScRefillReady p else Lookup.oreturn false) σ) = _
    rw [ha]
    cases h : scActive x
    · simp [scReleased, h, Lookup.oreturn]
    · simp [scReleased, h, hr h]
  simp [getScReleased, NonDet.getsThe, e, NonDet.assertOpt]; rfl

private theorem tcbScReleasedA {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {m : Fl4SpecA64.McState}
    {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit}
    (H : SchedSRN st Z m κ s σ) {sc : U64} (hc : sc ∈ Z.C) {x : SchedContext} {n : Nat}
    (hk : σ.kheap (scNameA m sc) = some (.schedContext x n)) :
    sporadic.sc_released st s sc = ok (scReleased σ.curTime x) := by
  obtain ⟨y, k, hy, hx⟩ := H.scr.sc sc hc
  rw [hk] at hy; cases hy
  have ha : sporadic.sc_active st s sc = ok (scActive x) := by
    unfold sporadic.sc_active
    rw [eq_of_spec_fd (obj.Sc.refill_max.spec (L := L) s sc), bind_ok]
    congr 1
    apply decide_eq_decide.2
    rw [gt_iff_valSc, hx.max]
    rfl
  unfold sporadic.sc_released
  rw [ha, bind_ok]
  by_cases h : scActive x = true
  · rw [if_pos h, scReleased, h, Bool.true_and]
    have hReady := getScRefillReady_eqA hk (H.inv.ne hk h)
    exact eq_of_spec_fd (WP.spec_mono (ready_refinesA H.scr H.sch.time hc hk h) fun b hb =>
      (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hReady.symm.trans hb)))).1.symm)
  · have h0 : scActive x = false := (Bool.not_eq_true _) ▸ h
    rw [if_neg h, scReleased, h0, Bool.false_and]


/-- `TcbScViewA` of a tracked SC that is not the view's idle SC. -/
theorem tcbScViewA_of {S : Type} {st : machine.Store S} [L : LawfulStore st] {Z : XSetsA} {m : Fl4SpecA64.McState}
    {κ : U64 → U64} {s : S} {σ : Fl4SpecA64.State Unit} (H : SchedSRN st Z m κ s σ) {p : U64} (hp : p ∈ Z.C)
    (h0 : p ≠ 0#u64) (hni : specPtr p ≠ m.idleScOf m.curCore) : TcbScViewA st s σ m p := by
  have hidle : specPtr p ≠ Fl4SpecA64.idleScPtr := H.sch.scOff p hp hni
  have hren : scRenA m p = specPtr p := by unfold scRenA; exact if_neg hni
  have hname : scNameA m p = specPtr p := by unfold scNameA; exact if_neg hni
  obtain ⟨z, n, hk, hz⟩ := H.scr.sc p hp
  have hrel := tcbScReleasedA H hp hk
  rw [hname] at hk
  refine ⟨h0, hren, fun q _ hq => ?_, z, n, hk, ?_, hrel, tcbGetReleasedA hk (H.inv.ne hk)⟩
  · unfold scRenA at hq
    split at hq
    · exact absurd hq.symm hidle
    · exact specPtr_inj hq
  · rw [hz.tcb, ← scTcbA_eqSc]

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {mc : Fl4SpecA64.McState} {s s' : S} {a a' : A} {t : U64} {ctx : tcb.Ctx} {x : error.Exc} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState} {argsU : List U64} {th : TypedHeapA} {kb : U64}
  {excaps : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)} {T : Set U64}

/-- `check_prio` against l4v `check_prio`. -/
theorem checkPrio_viewA {q p : U64} (hq : q ∈ T) (hM : McpRelA T mc (L.mem s) σ) :
    ∃ r, tcb.check_prio st s p q = ok r ∧ match r with
      | .Ok _ => (checkPrio (Z := Unit) p.bv (specPtr q)).run σ = ({(.ok (), σ)}, False)
      | .Err e => ∃ e', (checkPrio (Z := Unit) p.bv (specPtr q)).run σ = ({(.error e', σ)}, False) ∧
          VsErrRelA e e' := by
  obtain ⟨z, hz, hmcp, -⟩ := hM q hq
  have hgt : p.bv > BitVec.setWidth 64 z.tcbMcpriority ↔ p > L.mem s (mcpA q) := by
    show BitVec.setWidth 64 z.tcbMcpriority < p.bv ↔ L.mem s (mcpA q) < p
    rw [BitVec.lt_def, BitVec.toNat_setWidth_of_le (by decide), ← hmcp]
    rfl
  have hrun : (checkPrio (Z := Unit) p.bv (specPtr q)).run σ =
      (Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (p.bv > ucast 64 z.tcbMcpriority)
        (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.rangeError 0 (ucast 64 z.tcbMcpriority)))).run σ := by
    unfold checkPrio
    rw [run_bind_okD (run_liftE_stD (threadGet_eqSc Fl4SpecA64.Tcb.tcbMcpriority hz))]
  unfold tcb.check_prio
  rw [Fl4ProofsA64.P3.Sched.obj.Tcb.mcp.specA]
  simp only [bind_ok]
  by_cases h : p > L.mem s (mcpA q)
  · refine ⟨.Err (.Sys (.RangeError 0#u64 (L.mem s (mcpA q)))), by rw [if_pos h]; rfl, ?_⟩
    refine ⟨.rangeError 0 (BitVec.setWidth 64 z.tcbMcpriority), ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [hrun, show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (p.bv > ucast 64 z.tcbMcpriority)
        (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.rangeError 0 (ucast 64 z.tcbMcpriority))) =
        Fl4Spec.NonDetE.throwError (.rangeError 0 (ucast 64 z.tcbMcpriority)) from if_pos (hgt.2 h)]
      exact run_throwErrorD _ σ
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth_of_le (by decide), ← hmcp]
      rfl
  · refine ⟨.Ok (), by rw [if_neg h], ?_⟩
    show _ = _
    rw [hrun, show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (p.bv > ucast 64 z.tcbMcpriority)
      (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.rangeError 0 (ucast 64 z.tcbMcpriority))) = pure () from
      if_neg (fun c => h (hgt.1 c))]
    rfl

/-- `sched_params_sc`'s result against the spec run of `d` at `σ`. -/
def ScResA {β : Type} (σ : Fl4SpecA64.State Unit) (d : Fl4SpecA64.SEMonad Unit β) :
    core.result.Result obj.Sc error.Exc → Prop
  | .Ok _ => ∃ v, d.run σ = ({(.ok v, σ)}, False)
  | .Err e => ∃ e', d.run σ = ({(.error e', σ)}, False) ∧ VsErrRelA e e'

set_option maxHeartbeats 1000000 in
/-- `sched_params_sc` against l4v `decode_update_sc`. -/
theorem updateSc_viewA {slot : U64} {y : Fl4SpecA64.Cap} (hy : CapRelA (capA st s slot) y)
    {u : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb u))
    (hks : u.tcbSchedContext = optScA m (L.mem s (scA t)))
    (hbl : sched.is_blocked st s t = ok (ipcQueuedThreadState u.tcbState))
    (hcur : σ.curThread = specPtr (L.curW s))
    (hSc : ∀ p b, capA st s slot = .SchedContext p b → TcbScViewA st s σ m p)
    (cap : Fl4SpecA64.Cap) (hcap : objRefOf cap = specPtr t) (sl : Fl4SpecA64.CslotPtr) :
    ∀ r, tcb.sched_params_sc st s t slot = ok r → ScResA σ (decodeUpdateSc (Z := Unit) cap sl y) r := by
  intro r hr
  have htcb : (Fl4Spec.NonDetE.liftE (getTcbObjRef Fl4SpecA64.Tcb.tcbSchedContext (specPtr t)) :
      Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok u.tcbSchedContext, σ)}, False) :=
    run_liftE_stD (threadGet_eqSc Fl4SpecA64.Tcb.tcbSchedContext hk)
  have hcapA : obj.Slot.cap st slot s = ok (capA st s slot) := capA_eq (st := st) s slot
  have ill : ∀ r : core.result.Result obj.Sc error.Exc, r = .Err (.Sys .IllegalOperation) →
      (decodeUpdateSc (Z := Unit) cap sl y).run σ = ({(.error .illegalOperation, σ)}, False) →
      ScResA σ (decodeUpdateSc (Z := Unit) cap sl y) r := by
    rintro r rfl h
    exact ⟨_, h, Or.inl trivial⟩
  by_cases h0 : capA st s slot = .Null
  · have ey : y = .nullCap := by
      have e := hy.2
      rw [h0] at e
      exact e.symm
    subst ey
    rw [tcbSchedParamsSc_nullA (h0 ▸ hcapA)] at hr
    have hct : (Fl4Spec.NonDetE.liftE (Fl4Spec.NonDet.gets fun s : Fl4SpecA64.State Unit => s.curThread) :
        Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok σ.curThread, σ)}, False) := run_liftE_stD rfl
    by_cases hc : t = L.curW s
    · rw [if_pos hc] at hr
      refine ill r (ok_inj_ff hr).symm ?_
      unfold decodeUpdateSc
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hcap]
      rw [run_bind_okD htcb]
      try dsimp only
      rw [run_bind_okD hct]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (specPtr t = σ.curThread)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
        Fl4Spec.NonDetE.throwError .illegalOperation from if_pos (by rw [hcur, hc])]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    · rw [if_neg hc] at hr
      cases ok_inj_ff hr
      refine ⟨if u.tcbSchedContext ≠ none then some none else none, ?_⟩
      unfold decodeUpdateSc
      simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hcap]
      rw [run_bind_okD htcb]
      try dsimp only
      rw [run_bind_okD hct]
      rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (specPtr t = σ.curThread)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from
        if_neg (by rw [hcur]; exact fun c => hc (specPtr_inj c)), ndE_pure_bindD]
      rfl
  by_cases hS : ∃ p b, capA st s slot = .SchedContext p b
  swap
  · have hk' : ∀ p b, capA st s slot ≠ .SchedContext p b := fun p b c => hS ⟨p, b, c⟩
    rw [tcbSchedParamsSc_badCapA hcapA h0 hk'] at hr
    cases ok_inj_ff hr
    show ∃ e', _ ∧ _
    have hn : y ≠ .nullCap ∧ ∀ p n, y ≠ .schedContextCap p n := by
      have h := hy.2
      have hw := hy.1
      revert h h0 hk' hw
      generalize capA st s slot = c
      intro h0 hk' h hw
      unfold CapEqA at h
      split at h
      · exact ⟨fun e => (by cases e), fun _ _ e => (by cases e)⟩
      · subst h
        cases c
        case Null => exact absurd rfl h0
        case SchedContext => exact absurd rfl (hk' _ _)
        case PageDirectory => exact hw.elim
        case Pdpt => exact hw.elim
        case IoPortControl => exact hw.elim
        case IoPort => exact hw.elim
        case TdxControl => exact hw.elim
        case Frame =>
          simp only [absCapA, absFrameE]
          split <;> exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        all_goals exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨.invalidCapability 2, ?_, Or.inr ⟨2#u64, rfl, rfl⟩⟩
    unfold decodeUpdateSc
    simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hcap]
    rw [run_bind_okD htcb]
    cases y with
    | nullCap => exact absurd rfl hn.1
    | schedContextCap p n => exact absurd rfl (hn.2 p n)
    | _ => dsimp only; exact run_bind_errorD (run_throwErrorD _ σ) _
  obtain ⟨p, b, hq⟩ := hS
  have V := hSc p b hq
  obtain ⟨z, n, hz, hzt, hrel, hgr⟩ := V.obj
  have ey : y = .schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits) := by
    have e := hy.2
    rw [hq] at e
    exact e.symm
  subst ey
  have hold : obj.Tcb.sc st t s = ok (L.mem s (scA t)) := eq_of_spec_fd (obj.Tcb.sc.spec (L := L) s t)
  have hsct : obj.Sc.tcb st p s = ok (L.mem s (scTcbA p)) := by
    exact eq_of_spec_fd (obj.Sc.tcb.spec (L := L) s p)
  rw [tcbSchedParamsSc_contextA (show obj.Slot.cap st slot s = ok (.SchedContext p b) by rw [hcapA, hq]) hold] at hr
  have hst : (Fl4Spec.NonDetE.liftE (getScObjRef Fl4SpecA64.SchedContext.scTcb (specPtr p)) :
      Fl4SpecA64.SEMonad Unit _).run σ = ({(.ok z.scTcb, σ)}, False) :=
    run_liftE_stD (getScObjRef_eqTcbA hz)
  have hib : (Fl4Spec.NonDetE.liftE (isBlocked (specPtr t)) : Fl4SpecA64.SEMonad Unit _).run σ =
      ({(.ok (ipcQueuedThreadState u.tcbState), σ)}, False) := run_liftE_stD (isBlocked_eqTcbA hk)
  have hgr' : (Fl4Spec.NonDetE.liftE (getScReleased (specPtr p)) : Fl4SpecA64.SEMonad Unit _).run σ =
      ({(.ok (scReleased σ.curTime z), σ)}, False) := run_liftE_stD hgr
  set C := u.tcbSchedContext ≠
      some (objRefOf (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits))) ∧
    (u.tcbSchedContext ≠ none ∨ z.scTcb ≠ none) with hC
  have specIll : C ∨ (ipcQueuedThreadState u.tcbState = true ∧ scReleased σ.curTime z = false) →
      (decodeUpdateSc (Z := Unit) cap sl (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits))).run σ =
        ({(.error .illegalOperation, σ)}, False) := by
    intro h
    unfold decodeUpdateSc
    simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hcap]
    rw [run_bind_okD htcb]
    try dsimp only
    simp only [show objRefOf (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits)) = specPtr p
      from rfl, ndE_pure_bindD]
    rw [run_bind_okD hst]
    by_cases hc : C
    · rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) C
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
        Fl4Spec.NonDetE.throwError .illegalOperation from if_pos hc]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) C
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from if_neg hc, ndE_pure_bindD]
    obtain ⟨h1, h2⟩ := h.resolve_left hc
    rw [run_bind_okD hib, run_bind_okD hgr']
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
      (ipcQueuedThreadState u.tcbState = true ∧ ¬ scReleased σ.curTime z = true)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) =
      Fl4Spec.NonDetE.throwError .illegalOperation from if_pos ⟨h1, by rw [h2]; exact Bool.false_ne_true⟩]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  have specOk : ¬ C → ¬ (ipcQueuedThreadState u.tcbState = true ∧ ¬ scReleased σ.curTime z = true) →
      ∃ v, (decodeUpdateSc (Z := Unit) cap sl
        (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits))).run σ = ({(.ok v, σ)}, False) := by
    intro h1 h2
    refine ⟨if u.tcbSchedContext ≠ some (specPtr p) then some (some (specPtr p)) else none, ?_⟩
    unfold decodeUpdateSc
    simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, hcap]
    rw [run_bind_okD htcb]
    try dsimp only
    simp only [show objRefOf (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits)) = specPtr p
      from rfl, ndE_pure_bindD]
    rw [run_bind_okD hst]
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) C
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from if_neg h1,
      ndE_pure_bindD, run_bind_okD hib, run_bind_okD hgr']
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit)
      (ipcQueuedThreadState u.tcbState = true ∧ ¬ scReleased σ.curTime z = true)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.illegalOperation) = pure () from if_neg h2,
      ndE_pure_bindD]
    rfl
  have release : ¬ C → (do
      let blocked ← sched.is_blocked st s t
      if blocked then
        let released ← sporadic.sc_released st s p
        if released then ok (core.result.Result.Ok p) else error.illegal obj.Sc
      else ok (core.result.Result.Ok p)) = ok r →
      ScResA σ (decodeUpdateSc (Z := Unit) cap sl
        (.schedContextCap (specPtr p) (b.val - Fl4SpecA64.minSchedContextBits))) r := by
    intro hc h
    rw [hbl, bind_ok] at h
    cases hb : ipcQueuedThreadState u.tcbState with
    | false =>
      rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases ok_inj_ff h
      exact specOk hc (fun c => by rw [hb] at c; exact Bool.noConfusion c.1)
    | true =>
      rw [hb] at h
      simp only [ite_true, hrel, bind_ok] at h
      cases hrl : scReleased σ.curTime z with
      | true =>
        rw [hrl] at h
        simp only [ite_true] at h
        cases ok_inj_ff h
        exact specOk hc (fun c => c.2 hrl)
      | false =>
        rw [hrl] at h
        simp only [Bool.false_eq_true, ite_false, error.illegal] at h
        exact ill r (ok_inj_ff h).symm (specIll (Or.inr ⟨hb, hrl⟩))
  by_cases h1 : L.mem s (scA t) = p
  · rw [if_pos h1] at hr
    refine release (fun c => c.1 ?_) hr
    rw [hks, optScA, h1]
    rw [if_neg V.ne0, V.nm]
    try rfl
  rw [if_neg h1] at hr
  have hne : u.tcbSchedContext ≠ some (specPtr p) := by
    rw [hks, optScA]
    by_cases h2 : L.mem s (scA t) = 0#u64
    · rw [if_pos h2]; exact fun c => by cases c
    · rw [if_neg h2]
      exact fun c => h1 (V.ren _ h2 (Option.some.inj c))
  by_cases h2 : L.mem s (scA t) = 0#u64
  swap
  · rw [if_neg h2] at hr
    refine ill r (ok_inj_ff hr).symm (specIll (Or.inl ⟨hne, Or.inl ?_⟩))
    rw [hks, optScA, if_neg h2]
    exact fun c => by cases c
  rw [if_pos h2, hsct, bind_ok] at hr
  by_cases h3 : L.mem s (scTcbA p) = 0#u64
  · rw [if_pos h3] at hr
    refine release (fun c => ?_) hr
    rcases c.2 with d | d
    · exact d (by rw [hks, optScA, if_pos h2])
    · exact d (by rw [hzt, h3, optRefS_zero])
  · rw [if_neg h3] at hr
    refine ill r (ok_inj_ff hr).symm (specIll (Or.inl ⟨hne, Or.inr ?_⟩))
    rw [hzt, optRefS_ne h3]
    exact fun c => by cases c

set_option maxHeartbeats 2000000 in
theorem tcbSchedParams.decErrA (hA : ArchTotal ar) (hne : x ≠ .Preempted) (hst : smp.remote_tcb_stall st ar s a t = ok (s, a))
    (hAr : TcbArgsA st s ctx argsU) (hP : PlaceA th kb) (hX : ExtraOKA th (L.mem s) ctx.extra excaps)
    (hth : ∀ p, exAtA ctx.extra 0 ≠ 0#u64 → capA st s (exAtA ctx.extra 0) = .Thread p → p ∈ T)
    (hM : McpRelA T mc (L.mem s) σ)
    {u : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb u))
    (hks : u.tcbSchedContext = optScA m (L.mem s (scA t)))
    (hbl : sched.is_blocked st s t = ok (ipcQueuedThreadState u.tcbState))
    (hcur : σ.curThread = specPtr (L.curW s))
    (hSc : ∀ p b, exAtA ctx.extra 1 ≠ 0#u64 → capA st s (exAtA ctx.extra 1) = .SchedContext p b → TcbScViewA st s σ m p)
    (sl : Fl4SpecA64.CslotPtr)
    (h : tcb.decode st ar s a fl4_abi.label.TCBSetSchedParams t ctx = ok (.Err x, s', a')) :
    DecEA σ x (decodeSetSchedParams (Z := Unit) (argsU.map UScalar.bv) (.threadCap (specPtr t)) sl excaps) := by
  obtain ⟨hlen, hargs⟩ := hAr
  rw [tcbSetSchedParams_programA hst] at h
  unfold tcb.decode_set_sched_params at h
  have he0 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 0#usize (by simp) 2#u64
  have he1 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 1#usize (by simp) 2#u64
  have he2 := tcbExtraWL_okA (L := L) (ctx := ctx) hP hX 2#usize (by simp) 2#u64
  simp only [UScalar.ofNatCore_val_eq] at he0 he1 he2
  by_cases hc : 3 ≤ excaps.length ∧ 2#u64 ≤ ctx.length
  swap
  · have hx : x = .Sys .TruncatedMessage := by
      by_cases c0 : 0 < excaps.length ∧ 2#u64 ≤ ctx.length
      swap
      · rw [if_neg c0] at he0
        simp only [he0, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c0] at he0
      by_cases c1 : 1 < excaps.length ∧ 2#u64 ≤ ctx.length
      swap
      · rw [if_neg c1] at he1
        simp only [he0, he1, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Std.bind_tc_ok] at h
        exact tcbErr_injA h
      rw [if_pos c1] at he1
      have c2 : ¬ (2 < excaps.length ∧ 2#u64 ≤ ctx.length) := fun c => hc ⟨c.1, c.2⟩
      rw [if_neg c2] at he2
      simp only [he0, he1, he2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      exact tcbErr_injA h
    refine ⟨.truncatedMessage, ?_, Or.inl (by rw [hx]; exact trivial)⟩
    unfold decodeSetSchedParams
    by_cases ha : (argsU.map UScalar.bv).length < 2
    · rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 2)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
        Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos ha]
      exact run_bind_errorD (run_throwErrorD _ σ) _
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((argsU.map UScalar.bv).length < 2)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg ha, ndE_pure_bindD]
    have h3 : excaps.length < 3 := by
      refine Nat.lt_of_not_le fun c => hc ⟨c, ?_⟩
      rw [List.length_map, ← hlen] at ha
      scalar_tac
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (excaps.length < 3)
      (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) =
      Fl4Spec.NonDetE.throwError .truncatedMessage from if_pos h3]
    exact run_bind_errorD (run_throwErrorD _ σ) _
  obtain ⟨h3, h2⟩ := hc
  rw [if_pos ⟨by omega, h2⟩] at he0 he1 he2
  have ha : 2 ≤ argsU.length := by rw [← hlen]; scalar_tac
  match excaps, hX, h3, argsU, hargs, ha with
  | y0 :: y1 :: y2 :: ys, hX, _, p0 :: p1 :: rest, hargs, _ =>
    have hm := hargs 0#u64 p0 (by simp)
    have hp := hargs 1#u64 p1 (by simp)
    have s0 := srcOK_factsA hP (hX.2.1 0 (by simp))
    have s1 := srcOK_factsA hP (hX.2.1 1 (by simp))
    have s2 := srcOK_factsA hP (hX.2.1 2 (by simp))
    have c0 := s0.2.2.2.1
    have c1 := s1.2.2.2.1
    have c2 := s2.2.2.2.1
    rw [capAtA_eq (st := st)] at c0 c1 c2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at c0 c1 c2
    simp only [he0, he1, he2, hm, hp, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
    have hn2 : ¬ ((p0 :: p1 :: rest).map UScalar.bv).length < 2 := by simp
    have hn3 : ¬ (y0 :: y1 :: y2 :: ys).length < 3 := by simp
    unfold decodeSetSchedParams
    rw [show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) (((p0 :: p1 :: rest).map UScalar.bv).length < 2)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg hn2,
      ndE_pure_bindD,
      show Fl4Spec.NonDetE.whenE (σ := Fl4SpecA64.State Unit) ((y0 :: y1 :: y2 :: ys).length < 3)
        (Fl4Spec.NonDetE.throwError Fl4SpecA64.SyscallError.truncatedMessage) = pure () from if_neg hn3,
      ndE_pure_bindD]
    simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, List.getElem?_cons_zero, List.getElem?_cons_succ, the,
      Option.getD_some, List.map_cons]
    have hcap0 := capA_eq (st := st) s (exAtA ctx.extra 0)
    by_cases hq : ∃ q, capA st s (exAtA ctx.extra 0) = .Thread q
    swap
    · have hk' : ∀ q, capA st s (exAtA ctx.extra 0) ≠ .Thread q := fun q e => hq ⟨q, e⟩
      have hta : tcb.thread_arg st s (exAtA ctx.extra 0) 1#u64 = ok (.Err (.Sys (.InvalidCapability 1#u64))) := by
        unfold tcb.thread_arg
        rw [hcap0]
        simp only [bind_ok]
        cases hc : capA st s (exAtA ctx.extra 0) <;> first | rfl | exact absurd hc (hk' _)
      simp only [hta, bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      have hx := tcbErr_injA h
      refine ⟨.invalidCapability 1, ?_, Or.inr ⟨1#u64, hx, rfl⟩⟩
      have hy := notThreadCapA c0.2 hk'
      obtain ⟨yc, ysl⟩ := y0
      cases yc <;> first
        | exact absurd rfl (hy _)
        | exact run_bind_errorD (run_throwErrorD _ σ) _
    obtain ⟨q, hq⟩ := hq
    have hta : tcb.thread_arg st s (exAtA ctx.extra 0) 1#u64 = ok (.Ok q) := by
      unfold tcb.thread_arg
      simp only [hcap0, hq, bind_ok]
    have hy : y0.1 = .threadCap (specPtr q) := by
      have e := c0.2
      rw [hq] at e
      exact e.symm
    have hqT := hth q s0.1 hq
    simp only [hta, hy, bind_ok] at h ⊢
    try rw [run_ret_bindA]
    obtain ⟨r1, e1, k1⟩ := checkPrio_viewA (st := st) (s := s) (p := p0) hqT hM
    simp only [e1, bind_ok] at h
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      rw [tcbErr_injA h]
      obtain ⟨e', hr, hrel⟩ := k1
      exact ⟨e', run_bind_errorD hr _, hrel⟩
    | Ok _ =>
    obtain ⟨r2, e2, k2⟩ := checkPrio_viewA (st := st) (s := s) (p := p1) hqT hM
    simp only [e2, bind_ok] at h
    unfold DecEA
    rw [run_bind_okD k1]
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      rw [tcbErr_injA h]
      obtain ⟨e', hr, hrel⟩ := k2
      exact ⟨e', run_bind_errorD hr _, hrel⟩
    | Ok _ =>
    rw [run_bind_okD k2]
    simp only [bind_ok, Std.bind_tc_ok] at h
    obtain ⟨r3, e3, h⟩ : ∃ r3, tcb.sched_params_sc st s t (exAtA ctx.extra 1) = ok r3 ∧ _ := bind_eq_ok_std h
    have K := updateSc_viewA (st := st) (s := s) (t := t) (slot := exAtA ctx.extra 1) (y := y1.1) c1 hk hks hbl hcur
      (fun p b e => hSc p b s1.1 e) (.threadCap (specPtr t)) rfl sl r3 e3
    cases r3 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok] at h
      rw [tcbErr_injA h]
      obtain ⟨e', hr, hrel⟩ := K
      exact ⟨e', run_bind_errorD hr _, hrel⟩
    | Ok sc =>
    obtain ⟨v, hv⟩ := K
    rw [run_bind_okD hv]
    simp only [lift, bind_ok] at h
    obtain ⟨old, -, h⟩ := bind_eq_ok_std h
    have fin : ∀ flags : U64, (do
          let fh ← obj.Slot.cap st (exAtA ctx.extra 2) s
          let b ← faults.valid_fault_handler fh
          if b then
            let s1 ← tcb.restart_caller st s
            tcb.thread_control_sched st ar s1 a t ctx.slot (fh, exAtA ctx.extra 2) p0 p1 sc flags
          else
            let r7 ← error.invalid_cap Unit 3#u64
            ok (r7, s, a)) = ok (.Err x, s', a') →
        ∃ e', ((checkHandlerEp (Z := Unit) 3 y2 >>= fun fh => pure (Fl4SpecA64.TcbInvocation.threadControlSched
          (specPtr t) sl (some fh) (some (ucast 8 p0.bv, specPtr q)) (some (ucast 8 p1.bv, specPtr q)) v) :
            Fl4SpecA64.SEMonad Unit _)).run σ = ({(.error e', σ)}, False) ∧ VsErrRelA x e' := by
      intro flags h
      rw [capA_eq (st := st) s (exAtA ctx.extra 2), bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok_std h
      cases b with
      | true =>
        simp only [ite_true] at h
        obtain ⟨s1', -, h⟩ := bind_eq_ok_std h
        have K := tcb.thread_control_sched.preA (st := st) (ar := ar) hA s1' a t ctx.slot
          (capA st s (exAtA ctx.extra 2), exAtA ctx.extra 2) p0 p1 sc flags
        rw [h, WP.spec_ok] at K
        exact absurd (K x rfl) hne
      | false =>
        simp only [Bool.false_eq_true, ite_false, error.invalid_cap, bind_ok] at h
        have hx := tcbErr_injA h
        have hv : ¬ validFaultHandler y2.1 := by
          rw [validFH_eqA c2.2, ← tcbValidFaultHandlerA _ c2.1, hb]
          intro e
          exact Bool.noConfusion (ok_inj_ff e)
        refine ⟨.invalidCapability 3, ?_, Or.inr ⟨3#u64, hx, rfl⟩⟩
        refine run_bind_errorD ?_ _
        unfold checkHandlerEp
        rw [show Fl4Spec.NonDetE.unlessE (σ := Fl4SpecA64.State Unit) (validFaultHandler y2.1)
          (Fl4Spec.NonDetE.throwError (Fl4SpecA64.SyscallError.invalidCapability 3)) =
          Fl4Spec.NonDetE.throwError (.invalidCapability 3) from if_neg hv]
        exact run_bind_errorD (run_throwErrorD _ σ) _
    split at h <;> exact fin _ h

end

end

end Fl4ProofsA64.P3.ReplyErr
