/-
P3 (aarch64, A64-P3 Stage 3, kernel-entry composition, Plan A, item 4): **the exact spec outcome of
`activate_thread` and FL4's words for it**.

`activate_thread_exactA`: `sched.activate_thread` refines `fl4ActivateThread` with the outcome `τ` described
completely (`ActSpecA`): the current TCB `x` becomes `x2` (activated state, new registers, no yield target), at
most one SC loses its `scYieldFrom` and changes its consumed time, and nothing else of the heap moves. FL4's
register words of the current thread are `x2`'s registers, and the write set is the SC words and scheduler words of
`MWrA` plus the current thread's words `+256/264/272` (reply), `+3472` (yield target), `+512` (next IP) and `+3328`
(state).

Named premises: the activation is legal (`legal`), the saved `FAULT_IP` word is the spec's register (`pc`), [P]
`Fl4TicksToUsAgreeA`.

New module.
-/
import Fl4ProofsA64.P3.Stage3SchedActA
open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P1.W7.R.ST

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- The current thread's words `activate_thread` writes. -/
def ActWordA (t b : U64) : Prop :=
  b = wa t 256#u64 ∨ b = wa t 264#u64 ∨ b = wa t 272#u64 ∨ b = yieldA t ∨ b = wa t 512#u64 ∨ b = stA t

/-- **The spec outcome of activating the TCB at `q`** (module docstring). -/
structure ActSpecA (σ τ : State Unit) (q : ObjRef) (x x2 : Tcb) : Prop where
  at0 : σ.kheap q = some (.tcb x)
  at1 : τ.kheap q = some (.tcb x2)
  rest : τ = { σ with kheap := τ.kheap, schedulerAction := τ.schedulerAction }
  other : ∀ p, p ≠ q → τ.kheap p = σ.kheap p ∨ ∃ y n c, σ.kheap p = some (.schedContext y n) ∧
    τ.kheap p = some (.schedContext { y with scConsumed := c, scYieldFrom := none } n)
  tcb : ∃ f : Fl4SpecA64.Register → Fl4SpecA64.Word,
    x2 = ({ x with tcbState := activatedStateA x.tcbState, tcbArch := archTcbSetRegisters f x.tcbArch, tcbYieldTo := none } : Tcb)

private theorem yieldCancel_eqK {σ : State Unit} {p q : ObjRef} {x : Tcb} {y : SchedContext} {n : Nat}
    (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (ht : x.tcbYieldTo = some p) :
    schedContextCancelYieldTo (Z := Unit) q σ = ({((), yieldPairStA σ p q x y n false)}, False) := by
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  unfold schedContextCancelYieldTo getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), ht]
  change (updateSchedContext p _ >>= _) σ = _
  rw [nd_bind_oneSc (updateSchedContext_eqA hs _)]
  exact threadSet_eqSc _ (by rwa [updKSc_kheap, Function.update_of_ne hne])

private theorem yieldConsumed_exactA (cap : Ticks) (toUs : Ticks → Word64) {σ : State Unit} {p : ObjRef}
    {y : SchedContext} {n : Nat} (hk : σ.kheap p = some (.schedContext y n)) :
    ∃ tm c, schedContextUpdateConsumedWith (Z := Unit) cap toUs p σ =
      ({(tm, updKSc σ p (.schedContext { y with scConsumed := c } n))}, False) := by
  unfold schedContextUpdateConsumedWith
  rw [nd_bind_oneSc (getSchedContext_eqA hk), nd_pure_bindSc]
  split
  · refine ⟨toUs cap, y.scConsumed - cap, ?_⟩
    change (updateSchedContext p _ >>= _) σ = _
    rw [nd_bind_oneSc (updateSchedContext_eqA hk _)]
    rfl
  · refine ⟨toUs y.scConsumed, 0, ?_⟩
    change (updateSchedContext p _ >>= _) σ = _
    rw [nd_bind_oneSc (updateSchedContext_eqA hk _)]
    rfl

/-- **The exact outcome of `complete_yield_to`** on a TCB yielding to the SC at `p`. -/
theorem completeYield_stateA (cap : Ticks) (toUs : Ticks → Word64) {σ : State Unit} {p q : ObjRef} {x : Tcb}
    {y : SchedContext} {n : Nat} (hk : σ.kheap q = some (.tcb x)) (hs : σ.kheap p = some (.schedContext y n))
    (hyt : x.tcbYieldTo = some p) :
    ∃ c d, completeYieldToWith (Z := Unit) cap toUs q σ =
      ({((), { σ with kheap := (Function.update (Function.update σ.kheap p
        (some (.schedContext { y with scConsumed := c, scYieldFrom := none } n))) q
        (some (.tcb (yieldDoneA x d)))) })}, False) := by
  have hne : q ≠ p := fun e => by rw [e, hs] at hk; cases hk
  obtain ⟨tm, c, hup⟩ := yieldConsumed_exactA cap toUs hs
  let y' : SchedContext := { y with scConsumed := c }
  let σ1 := updKSc σ p (.schedContext y' n)
  have hz : σ1.kheap q = some (.tcb x) := by
    change (updKSc σ p _).kheap q = _
    rw [updKSc_kheap, Function.update_of_ne hne]
    exact hk
  let z := yieldRegA (yieldRegA (yieldRegA x badge_register 0) .x2 (ucast 64 tm)) msg_info_register
    (messageInfoToData ⟨natToLen 1, 0, 0, 0⟩)
  let σ2 := updKSc σ1 q (.tcb z)
  have hreply : replyFromKernel (Z := Unit) q (0, wordsFromTime tm) σ1 = ({((), σ2)}, False) :=
    yield_reply_wordA hz _
  have hz2 : σ2.kheap q = some (.tcb z) := updKSc_same _ _ _
  have hs2 : σ2.kheap p = some (.schedContext y' n) := by
    change (updKSc σ1 q (.tcb z)).kheap p = _
    rw [updKSc_kheap, Function.update_of_ne hne.symm]
    exact updKSc_same _ _ _
  have cancel := yieldCancel_eqK hz2 hs2 (show z.tcbYieldTo = some p from hyt)
  refine ⟨c, ucast 64 tm, ?_⟩
  have e : yieldPairStA σ2 p q z y' n false = { σ with kheap := (Function.update (Function.update σ.kheap p
      (some (.schedContext { y with scConsumed := c, scYieldFrom := none } n))) q
      (some (.tcb (yieldDoneA x (ucast 64 tm))))) } := by
    have k : (yieldPairStA σ2 p q z y' n false).kheap = Function.update (Function.update σ.kheap p
        (some (.schedContext { y with scConsumed := c, scYieldFrom := none } n))) q
        (some (.tcb (yieldDoneA x (ucast 64 tm)))) := by
      funext r
      change (updKSc (updKSc σ2 p (.schedContext { y' with scYieldFrom := none } n))
        q (.tcb { z with tcbYieldTo := none })).kheap r = _
      simp only [σ2, σ1, updKSc_kheap]
      by_cases hq : r = q
      · subst hq
        rw [Function.update_self, Function.update_self]
        rfl
      rw [Function.update_of_ne hq, Function.update_of_ne hq]
      by_cases hp : r = p
      · subst hp
        rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne hp, Function.update_of_ne hq, Function.update_of_ne hp,
        Function.update_of_ne hp]
    rw [← k]
    rfl
  rw [← e]
  unfold completeYieldToWith getTcbObjRef
  rw [nd_bind_oneSc (threadGet_eqSc _ hk), hyt]
  change (((schedContextUpdateConsumedWith cap toUs p >>= fun c => replyFromKernel q (0, wordsFromTime c)) >>= _) σ) = _
  rw [nd_bind_assocSc, nd_bind_oneSc hup, nd_bind_oneSc hreply]
  exact cancel

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- **The yield stage, exactly**: FL4's reply words are the spec TCB's registers. -/
theorem activate_yield_exactA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A) {t : U64}
    (ht : t ∈ Z.T) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64)
    {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (htu : Fl4TicksToUsAgreeA ar a) :
    (do
      let i ← obj.Tcb.yield_to st t s
      if i != 0#u64 then schedcontext.complete_yield_to st ar s a t else ok (s, a)) ⦃ r => r.2 = a ∧
      (x.tcbYieldTo = none ∧ r.1 = s ∨
       ∃ p y n c d, x.tcbYieldTo = some p ∧ σ.kheap p = some (.schedContext y n) ∧
         activationYieldA (specPtr t) σ = ({((), { σ with kheap := (Function.update (Function.update σ.kheap p
           (some (.schedContext { y with scConsumed := c, scYieldFrom := none } n))) (specPtr t)
           (some (.tcb (yieldDoneA x d)))) })}, False) ∧
         L.mem r.1 (wa t 256#u64) = 0#u64 ∧
         (L.mem r.1 (wa t 264#u64)).bv = messageInfoToData ⟨natToLen 1, 0, 0, 0⟩ ∧
         (L.mem r.1 (wa t 272#u64)).bv = d) ⦄ := by
  obtain ⟨x0, h0, hv⟩ := H.links.tcb t ht
  rw [hk] at h0; cases h0
  let sc := L.mem s (yieldA t)
  rw [eq_of_spec_fd (obj.Tcb.yield_to.spec s t), bind_ok]
  change (if sc != 0#u64 then _ else _) ⦃ _ ⦄
  by_cases hsc : sc = 0#u64
  · rw [if_neg (by simp [hsc]), WP.spec_ok]
    refine ⟨rfl, Or.inl ⟨?_, rfl⟩⟩
    rw [hv]
    change optScA m sc = none
    rw [hsc]; simp [optScA]
  · rw [if_pos (bne_iff_ne.2 hsc)]
    obtain ⟨hc, y, n, hy, hFrom⟩ := H.links.toSc t ht hsc
    have eq : L.mem s (scYieldFromA sc) = t := by
      obtain ⟨y0, n0, e, R⟩ := H.sched.scr.sc sc hc
      rw [hy] at e; cases e
      have e := hFrom
      have haddr : scYieldFromA sc = scWA sc 56#u64 := by unfold scYieldFromA scWA layout.sc.YIELD_FROM; rfl
      rw [R.yieldFrom, ← haddr] at e
      have en : L.mem s (scYieldFromA sc) ≠ 0#u64 := by
        intro h; rw [h, optRefS_zero] at e; cases e
      rw [optRefS_ne en] at e
      exact specPtr_inj (Option.some.inj e)
    have t0 : t ≠ 0#u64 := fun h => (H.sched.core.tcbs t ht).ne0 (by rw [h]; rfl)
    have hyt : x.tcbYieldTo = some (scNameA m sc) := by
      rw [hv]
      change optScA m sc = some _
      simp [optScA, hsc, scNameA_eq]
    obtain ⟨c, d, hspec⟩ := completeYield_stateA fl4MaxConsumedTicks fl4TicksToUs hk hy hyt
    refine WP.spec_mono (yield_complete_liveWithA H.sched H.states H.mcp H.links a hc hC0 t0 eq
      fl4MaxConsumedTicks fl4TicksToUs rfl htu) ?_
    rintro r ⟨arch, τ, _, _, _, _, _, _, _, _, _, _, _, he, -, d', done, w256, w264, w272⟩
    have eτ : τ = _ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1
      (congrArg Prod.fst (he.symm.trans hspec)))).2
    have hd : d' = d := by
      have h := done x hk
      rw [eτ] at h
      change Function.update _ (specPtr t) _ (specPtr t) = _ at h
      rw [Function.update_self] at h
      have h := KernelObject.tcb.inj (Option.some.inj h)
      have h2 := congrArg (fun z : Tcb => z.tcbArch.tcbContext.userRegs .x2) h
      simp only [yieldDoneA, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, msg_info_register] at h2
      rw [Function.update_of_ne (show Register.x2 ≠ msgInfoRegister by decide),
        Function.update_of_ne (show Register.x2 ≠ msgInfoRegister by decide),
        Function.update_self, Function.update_self] at h2
      exact h2.symm
    refine ⟨arch, Or.inr ⟨_, y, n, c, d, hyt, hy, ?_, w256, w264, hd ▸ w272⟩⟩
    unfold activationYieldA getTcbObjRef
    rw [nd_bind_oneSc (threadGet_eqSc _ hk), hyt]
    unfold NonDet.when
    rw [if_pos (by simp)]
    exact hspec

theorem tcbRegOffA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (H : SchedSRN st Z m κ s σ) {t K : U64} (ht : t ∈ Z.T) (h1 : 256 ≤ K.val) (h2 : K.val < 552) :
    ¬ MWrA (st := st) Z m σ s (wa t K) := by
  have off := tcbLowOffA (K := K) H ht (by omega)
  have ne {v K' : U64} (hv : v ∈ Z.T) (hK : K'.val < 4096) (hn : K.val ≠ K'.val) : wa t K ≠ wa v K' :=
    field_ne (H.core.tcbs t ht) (H.core.tcbs v hv) (by omega) hK (fun _ => hn)
  exact not_mwrA (fun e => off.2 (Or.inr (Or.inr (Or.inr (Or.inr e)))))
    (fun v hv => by
      rw [scA_eq, nextA_eq', prevA_eq', inqA_eq]
      refine ⟨ne hv (by decide) ?_, ne hv (by decide) ?_, ne hv (by decide) ?_, ne hv (by decide) ?_⟩ <;>
        (intro h; revert h2; rw [h]; decide)) off.1

/-- The state stage: nothing for a non-restarting thread; a restarting one gets its `FAULT_IP` word as `NEXT_IP`. -/
theorem activate_state_wordA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (legal : ActivateStateOKA x.tcbState) :
    (do
      let ts ← obj.Tcb.state st t s
      if ts = sched.TS_RESTART then
        let saved ← obj.Tcb.reg st t s layout.reg.FAULT_IP
        let s' ← obj.Tcb.set_reg st t s layout.reg.NEXT_IP saved
        let s'' ← sched.set_thread_state st s' t sched.TS_RUNNING
        ok (s'', a)
      else ok (s, a)) ⦃ r =>
      (x.tcbState ≠ .restart → r.1 = s) ∧
      (x.tcbState = .restart → L.mem r.1 (wa t 512#u64) = L.mem s (regWA t layout.reg.FAULT_IP)) ⦄ := by
  have code := H.states t ht x hk
  have stRead : L.mem s (stA t) = sched.TS_RESTART ↔ x.tcbState = .restart := by
    have e : (u v : U64) → (u = v ↔ u.val = v.val) :=
      fun _ _ => ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    rw [e, code]
    unfold sched.TS_RESTART
    rcases legal with h | h | h | h <;> rw [h] <;> decide
  refine WP.spec_bind (obj.Tcb.state.spec s t) ?_
  intro ts hts
  rw [hts]
  by_cases hR : x.tcbState = .restart
  · rw [if_pos (stRead.2 hR)]
    rw [tcb_reg_eqA, bind_ok]
    have htA := H.sched.core.tcbs t ht
    have al : Aligned (wa t 512#u64) := field_aligned htA (by decide) (by decide)
    refine WP.spec_bind (spec_andA
      (activateWritePcA H ht hk (L.mem s (regWA t layout.reg.FAULT_IP)) .nextIP (offset := 512#u64) (Or.inl rfl)
        (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]) (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]))
      (obj.Tcb.set_reg.wrK s t layout.reg.NEXT_IP _ htA (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]))) ?_
    rintro s' ⟨H', k, hk', e⟩
    have ek : k = 512#u64 := UScalar.eq_of_val_eq (hk'.trans (by simp [layout.reg.NEXT_IP, layout.reg.ELR_EL1]))
    have codeR : sched.TS_RUNNING.val = tsCodeA .running := by unfold sched.TS_RUNNING tsCodeA; rfl
    refine WP.spec_bind (yieldRunnableA H' ht (updKSc_same _ _ _)
      (by change runnable x.tcbState = _; rw [hR]; rfl)
      (by rfl : runnable ThreadState.running = true) codeR) ?_
    rintro s'' ⟨τ, -, -, -, -, -, -, w2⟩
    rw [WP.spec_ok]
    refine ⟨fun h => (h hR).elim, fun _ => ?_⟩
    change L.mem s'' (wa t 512#u64) = _
    have keep : L.mem s'' (wa t 512#u64) = L.mem s' (wa t 512#u64) := by
      refine w2.mem_eq al ?_
      rintro (h | h)
      · exact tcbRegOffA H'.sched.toSchedSRN ht (K := 512#u64) (by decide) (by decide) (Or.inr h)
      · rw [stA_eq] at h
        exact field_ne htA htA (by decide) (by decide) (fun _ => by decide) h
    rw [keep, e, ek, L.mem_wr_same al]
  · rw [if_neg (fun h => hR (stRead.1 h)), WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => (hR h).elim⟩

private theorem wordsK {t : U64} (ht : TcbAddr t) (r : Register) :
    ∃ K : U64, K.val = 256 + 8 * (regIdxA r).val ∧ (regIdxA r).val < 37 ∧ Endp.regA t (regIdxA r) = wa t K := by
  have h37 : (regIdxA r).val < 37 := by cases r <;> decide
  refine ⟨⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩, ?_, h37, ?_⟩
  · show (BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · have hK : (⟨BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)⟩ : U64).val = 256 + 8 * (regIdxA r).val := by
      show (BitVec.ofNat 64 (256 + 8 * (regIdxA r).val)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    apply UScalar.eq_of_val_eq
    rw [regA_val ht h37, field_val ht (by rw [hK]; omega), hK]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem activate_walkA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (regs : ∀ r, (L.mem s (Endp.regA (L.curW s) (regIdxA r))).bv = x.tcbArch.tcbContext.userRegs r) :
    sched.activate_thread st ar s a ⦃ r => ∃ τ x2,
      fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) ∧
      ActSpecA σ τ σ.curThread x x2 ∧
      (∀ rg, (L.mem r.1 (Endp.regA (L.curW s) (regIdxA rg))).bv = x2.tcbArch.tcbContext.userRegs rg) ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ActWordA (L.curW s) b) ⦄ := by
  have pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP := by
    have r := regs .faultIP
    have e : regIdxA .faultIP = layout.reg.FAULT_IP := by unfold regIdxA layout.reg.FAULT_IP; rfl
    rw [e] at r
    exact r
  let t := L.curW s
  have ht := H.sched.curT
  have htσ := H.sched.sch.curThread
  have hk0 := hk
  rw [htσ] at hk
  have htA := H.sched.core.tcbs t ht
  have N := H.sched.toSchedSRN
  unfold sched.activate_thread
  refine WP.spec_bind (sched.cur_thread.spec s) ?_
  intro ct hct
  rw [show ct = t from hct, ← cfgResultAssocA]
  refine WP.spec_bind (spec_andA (activate_yield_refinesA H a ht hC0 hk htu)
    (spec_andA (activate_yield_footA H a ht hC0 hk htu) (activate_yield_exactA H a ht hC0 hk htu))) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ea, σ1, x1, he, H1, hC1, h1, hS, hP, hWord⟩, W1, -, Y⟩
  simp only [uncurry_apply_pair] at W1 Y ⊢
  change a1 = a at ea
  subst a1
  have legal1 : ActivateStateOKA x1.tcbState := hS.symm ▸ legal
  have pc1 : (L.mem s1 (regWA t layout.reg.FAULT_IP)).bv = x1.tcbArch.tcbContext.userRegs .faultIP := by
    rw [hWord, hP]; exact pc
  -- the yield stage's spec state
  have YS : (∃ y2 : Tcb, σ1.kheap (specPtr t) = some (.tcb y2) ∧
        (∃ f : Fl4SpecA64.Register → Fl4SpecA64.Word,
          y2 = ({ x with tcbArch := archTcbSetRegisters f x.tcbArch, tcbYieldTo := none } : Tcb)) ∧
        (∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p ∨ ∃ y n c, σ.kheap p = some (.schedContext y n) ∧
          σ1.kheap p = some (.schedContext { y with scConsumed := c, scYieldFrom := none } n)) ∧
        σ1 = { σ with kheap := σ1.kheap } ∧
        (∀ rg, (L.mem s1 (Endp.regA t (regIdxA rg))).bv = y2.tcbArch.tcbContext.userRegs rg)) := by
    have far (K : U64) (h1 : 256 ≤ K.val) (h2 : K.val < 552) (hne : K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272) :
        L.mem s1 (wa t K) = L.mem s (wa t K) → True := fun _ => trivial
    have keepR (K : U64) (h1 : 256 ≤ K.val) (h2 : K.val < 552) (h8 : K.val % 8 = 0)
        (hne : K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272) : L.mem s1 (wa t K) = L.mem s (wa t K) := by
      refine W1.mem_eq (field_aligned htA (by omega) h8) ?_
      rintro (h | (h | h | h) | h)
      · exact tcbRegOffA N ht h1 h2 h
      · exact field_ne htA htA (by omega) (by decide) (fun _ => by simpa using hne.1) h
      · exact field_ne htA htA (by omega) (by decide) (fun _ => by simpa using hne.2.1) h
      · exact field_ne htA htA (by omega) (by decide) (fun _ => by simpa using hne.2.2) h
      · change wa t K = wa t 3472#u64 at h
        exact field_ne htA htA (by omega) (by decide) (fun _ => by simp; omega) h
    rcases Y with ⟨hn, hs⟩ | ⟨p, y, n, c, d, hyt, hy, hact, w256, w264, w272⟩
    · have eσ : σ1 = σ := by
        have h : activationYieldA (specPtr t) σ = ({((), σ)}, False) := by
          unfold activationYieldA getTcbObjRef
          rw [nd_bind_oneSc (threadGet_eqSc _ hk), hn]
          simp [NonDet.when]
          rfl
        exact ((Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (he.symm.trans h)))).2)
      subst eσ
      refine ⟨x, hk, ⟨x.tcbArch.tcbContext.userRegs, ?_⟩, fun _ _ => Or.inl rfl, rfl, fun rg => ?_⟩
      · cases x
        simp only [archTcbSetRegisters] at hn ⊢
        subst hn
        rfl
      · rw [hs]; exact regs rg
    · have eσ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (he.symm.trans hact)))).2
      have hne : specPtr t ≠ p := fun e => by rw [e, hy] at hk; cases hk
      refine ⟨yieldDoneA x d, ?_, ⟨(yieldDoneA x d).tcbArch.tcbContext.userRegs, rfl⟩, fun q hq => ?_, ?_,
        fun rg => ?_⟩
      · rw [eσ]; exact Function.update_self _ _ _
      · rw [eσ]
        change Function.update (Function.update σ.kheap p _) (specPtr t) _ q = σ.kheap q ∨ _
        rw [Function.update_of_ne hq]
        by_cases hp : q = p
        · subst hp
          refine Or.inr ⟨y, n, c, hy, ?_⟩
          change Function.update (Function.update σ.kheap q _) (specPtr t) _ q = _
          rw [Function.update_of_ne hq, Function.update_self]
        · exact Or.inl (Function.update_of_ne hp _ _)
      · rw [eσ]
      · obtain ⟨K, hK, h37, eK⟩ := wordsK htA rg
        rw [eK]
        have regsD : ∀ r, (yieldDoneA x d).tcbArch.tcbContext.userRegs r =
            (if r = .x1 then messageInfoToData ⟨natToLen 1, 0, 0, 0⟩
             else if r = .x2 then d else if r = .x0 then 0 else x.tcbArch.tcbContext.userRegs r) := by
          intro r
          simp only [yieldDoneA, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, badge_register,
            msg_info_register]
          simp only [Function.update_apply]
          rfl
        rw [regsD]
        by_cases h0 : rg = .x0
        · subst h0
          have : K = 256#u64 := UScalar.eq_of_val_eq (by rw [hK]; rfl)
          rw [this, w256, if_neg (by decide), if_neg (by decide), if_pos rfl]
          rfl
        by_cases h1' : rg = .x1
        · subst h1'
          have : K = 264#u64 := UScalar.eq_of_val_eq (by rw [hK]; rfl)
          rw [this, w264, if_pos rfl]
        by_cases h2' : rg = .x2
        · subst h2'
          have : K = 272#u64 := UScalar.eq_of_val_eq (by rw [hK]; rfl)
          rw [this, w272, if_neg (by decide), if_pos rfl]
        rw [if_neg h1', if_neg h2', if_neg h0]
        have hne3 : K.val ≠ 256 ∧ K.val ≠ 264 ∧ K.val ≠ 272 := by
          rw [hK]
          revert h0 h1' h2'
          cases rg <;> simp [regIdxA]
        rw [keepR K (by omega) (by omega) (by omega) hne3, ← eK]
        exact regs rg
  obtain ⟨y2, hy2, ⟨f2, ey2⟩, other1, rest1, regs1⟩ := YS
  have eState : y2.tcbState = x.tcbState := by rw [ey2]
  have x1eq : x1 = y2 := by
    rw [h1] at hy2
    exact KernelObject.tcb.inj (Option.some.inj hy2)
  subst x1eq
  refine WP.spec_mono (spec_andA (activate_state_refinesA H1 a ht h1 legal1 pc1)
    (spec_andA (activate_state_footA H1 a ht h1 legal1 pc1) (activate_state_wordA H1 a ht h1 legal1))) ?_
  rintro r ⟨⟨arch, τ, hτ, -, hC2, -⟩, W2, same, word⟩
  have hCur := hC2.trans hC1
  have al : ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → Aligned (wa t K) := fun K h1 h2 => field_aligned htA h1 h2
  have hk1 : L.ksb s1 = L.ksb s := W1.1
  have hz1 : SSzA σ σ1 := fun p y n h => by
    rcases eq_or_ne p (specPtr t) with e | e
    · rw [e, h1] at h; cases h
    · rcases other1 p e with o | ⟨y0, n0, c, h0, h0'⟩
      · exact ⟨y, o ▸ h⟩
      · rw [h0'] at h
        injection Option.some.inj h with _ en
        exact ⟨y0, en ▸ h0⟩
  have ww : WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ActWordA t b) := by
    refine (W1.trans W2).mono fun b hb => ?_
    rcases hb with ((h | (h | h | h) | h) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inl (Or.inr (swr_ksb rfl hk1 h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- the spec outcome
  have F : ∃ x2 : Tcb, τ.kheap (specPtr t) = some (.tcb x2) ∧ (∀ p, p ≠ specPtr t → τ.kheap p = σ1.kheap p) ∧
      τ = { σ1 with kheap := τ.kheap, schedulerAction := τ.schedulerAction } ∧
      (∃ f : Fl4SpecA64.Register → Fl4SpecA64.Word,
        x2 = ({ x with tcbState := activatedStateA x.tcbState, tcbArch := archTcbSetRegisters f x.tcbArch, tcbYieldTo := none } : Tcb)) ∧
      (∀ rg, (L.mem r.1 (Endp.regA t (regIdxA rg))).bv = x2.tcbArch.tcbContext.userRegs rg) := by
    by_cases hR : x.tcbState = .restart
    · have hR1 : x1.tcbState = .restart := by rw [eState]; exact hR
      let pcv := x1.tcbArch.tcbContext.userRegs .faultIP
      let x2 : Tcb := { yieldRegA x1 .nextIP pcv with tcbState := .running }
      have spec : fl4ActivateState (Z := Unit) (specPtr t) σ1 =
          ({((), stsActA (updKSc (updKSc σ1 (specPtr t) (.tcb (yieldRegA x1 .nextIP pcv))) (specPtr t)
            (.tcb x2)) (specPtr t))}, False) := by
        unfold fl4ActivateState getThreadState
        rw [nd_bind_oneSc (threadGet_eqSc _ h1), hR1]
        dsimp only
        unfold getRestartPC setNextPC
        rw [nd_bind_oneSc (asUser_getRegister_eqA h1 .faultIP), nd_bind_oneSc (yieldAsUserRegA h1 .nextIP _)]
        exact yieldSetStateSpecA (updKSc_same _ _ _) _
      have eτ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hτ.symm.trans spec)))).2
      have kh : τ.kheap = Function.update σ1.kheap (specPtr t) (some (.tcb x2)) := by
        rw [eτ]
        unfold stsActA
        split <;> exact Function.update_idem _ _ _
      refine ⟨x2, by rw [kh]; exact Function.update_self _ _ _, fun p hp => by rw [kh, Function.update_of_ne hp],
        ?_, ⟨x2.tcbArch.tcbContext.userRegs, ?_⟩, fun rg => ?_⟩
      · rw [eτ]; unfold stsActA; split <;> rfl
      · simp only [x2, hR, activatedStateA, ey2, yieldRegA, archTcbSetRegisters]
      · obtain ⟨K, hK, h37, eK⟩ := wordsK htA rg
        have xr : x2.tcbArch.tcbContext.userRegs rg =
            if rg = .nextIP then pcv else x1.tcbArch.tcbContext.userRegs rg := by
          simp only [x2, yieldRegA, archTcbSetRegisters, archTcbGetRegisters, Function.update_apply]
        rw [xr]
        by_cases hn : rg = .nextIP
        · subst hn
          have : K = 512#u64 := UScalar.eq_of_val_eq (by rw [hK]; rfl)
          rw [if_pos rfl, eK, this, word hR1]
          exact pc1
        · rw [if_neg hn, eK]
          have hne : K.val ≠ 512 := by
            rw [hK]; revert hn; cases rg <;> simp [regIdxA]
          have keep : L.mem r.1 (wa t K) = L.mem s1 (wa t K) := by
            refine W2.mem_eq (al K (by omega) (by omega)) ?_
            rintro (h | h | h)
            · exact field_ne htA htA (by omega) (by decide) (fun _ => by simpa using hne) h
            · exact tcbRegOffA H1.sched.toSchedSRN ht (K := K) (by omega) (by omega) (Or.inr h)
            · rw [stA_eq] at h
              exact field_ne htA htA (by omega) (by decide) (fun _ => by simp; omega) h
          rw [keep, ← eK]
          exact regs1 rg
    · have hR1 : x1.tcbState ≠ .restart := by rw [eState]; exact hR
      have spec : fl4ActivateState (Z := Unit) (specPtr t) σ1 = ({((), σ1)}, False) := by
        unfold fl4ActivateState getThreadState
        rw [nd_bind_oneSc (threadGet_eqSc _ h1)]
        rcases legal1 with e | e | e | e
        · rw [e]; rfl
        · exact (hR1 e).elim
        · rw [e]; rfl
        · rw [e]; rfl
      have eτ : τ = σ1 :=
        (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hτ.symm.trans spec)))).2
      refine ⟨x1, by rw [eτ]; exact h1, fun _ _ => by rw [eτ], by rw [eτ], ⟨f2, ?_⟩, fun rg => ?_⟩
      · rw [ey2]
        have : activatedStateA x.tcbState = x.tcbState := by
          revert hR; cases x.tcbState <;> simp [activatedStateA]
        rw [this]
      · rw [same hR1]
        exact regs1 rg
  obtain ⟨x2, hx2, o2, rest2, tcbx, regs2⟩ := F
  have spec : fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) := by
    unfold fl4ActivateThread
    rw [nd_gets_bindSc, htσ]
    rw [← nd_bind_assocSc]
    change (activationYieldA (specPtr t) >>= fun _ => fl4ActivateState (specPtr t)) σ = _
    rw [nd_bind_oneSc he]
    exact hτ
  refine ⟨τ, x2, spec, ?_, regs2, ww⟩
  rw [htσ]
  refine ⟨hk, hx2, ?_, fun p hp => ?_, tcbx⟩
  · conv_lhs => rw [rest2, rest1]
  · rw [o2 p hp]
    exact other1 p hp

/-- **`activate_thread`, exactly** (module docstring). -/
theorem activate_thread_exactA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} (H : YieldQueueRelA (st := st) Z m κ s σ) (a : A)
    (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) (htu : Fl4TicksToUsAgreeA ar a)
    {x : Tcb} (hk : σ.kheap σ.curThread = some (.tcb x)) (legal : ActivateStateOKA x.tcbState)
    (regs : ∀ r, (L.mem s (Endp.regA (L.curW s) (regIdxA r))).bv = x.tcbArch.tcbContext.userRegs r) :
    sched.activate_thread st ar s a ⦃ r => r.2 = a ∧ ∃ τ x2,
      fl4ActivateThread (Z := Unit) σ = ({((), τ)}, False) ∧
      YieldQueueRelA (st := st) Z m κ r.1 τ ∧ τ.curThread = σ.curThread ∧
      ActSpecA σ τ σ.curThread x x2 ∧
      (∀ rg, (L.mem r.1 (Endp.regA (L.curW s) (regIdxA rg))).bv = x2.tcbArch.tcbContext.userRegs rg) ∧
      WritesIn st s r.1 (fun b => MWrA (st := st) Z m σ s b ∨ ActWordA (L.curW s) b) ∧
      SchedFrameA σ τ ∧ WritesIn st s r.1 (SchedStepWA (st := st) Z m σ s) ⦄ := by
  have pc : (L.mem s (regWA (L.curW s) layout.reg.FAULT_IP)).bv = x.tcbArch.tcbContext.userRegs .faultIP := by
    have r := regs .faultIP
    have e : regIdxA .faultIP = layout.reg.FAULT_IP := by unfold regIdxA layout.reg.FAULT_IP; rfl
    rw [e] at r
    exact r
  refine WP.spec_mono (spec_andA (activate_thread_stepA H a hC0 htu hk legal pc)
    (activate_walkA H a hC0 htu hk legal regs)) ?_
  rintro r ⟨⟨ea, τ, e1, H2, hC, -, SF, W⟩, τ', x2, e2, SP, rw', ww⟩
  have : τ' = τ := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (e2.symm.trans e1)))).2
  subst this
  exact ⟨ea, τ', x2, e1, H2, hC, SP, rw', ww, SF, W⟩

end

end

end Fl4ProofsA64.P3.Sched
