/-
P3 (AArch64, delete hooks W3, contract §77): **the Thread finaliser's middle at the record** (slice 2, step 3): after
the front (`Vcpu.thrFront_recA`), `timer.remove t`, the SC unbinding and `sched.suspend t` refine
`unbind_from_sc t` and then `fl4CancelRun t >>= suspend t`, and `JStage3TA` holds again.

* `JStage3TA.suspReadyA`: `suspend_recA`'s `TcbSuspendReadyA` from the record, given `RUN_VCPU = 0`. The reply case
  comes from P1's `ReplyInv0.reply` through `EpStateRel` (`repOKA`'s pattern), the queue cases from `blkQ`, `runS`
  from `VcpuCoreA`, and `on` from [S] `numNodes = 1`.
* `JStage3TA.stepNW_vcA`: a `SchedStepNWA` step keeps every TCB's VCPU word (+3664).
* `JStage3TA.thrMid_recA`: `timerRm_recA`, then `thrSc_recA`, then `suspend_recA`.

Premises: [P] `hA`, `hCs`, `hmb`, `hmax`, `htu`; [S] `h1`. Caller hypotheses: `hti` / `hidles`
(`JStage3TA.notIdle_of_capA` at the finalised thread cap), `hrw` (`RUN_VCPU = 0`, the front's export after
`vcpu.detach`), and `hQ7`.
-/
import Fl4ProofsA64.P3.DelThrScA
import Fl4ProofsA64.P3.DelSuspendA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- **`suspend_recA`'s readiness from the record** (module docstring). -/
theorem JStage3TA.suspReadyA [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    {t : U64} (ht : t ∈ Z.T) (hrw : L.mem s (runVcpuA t) = 0#u64) :
    ∃ x, TcbSuspendReadyA st Z m N E Rp s σ t x := by
  obtain ⟨x, hx, hrel⟩ := J.ep.tcb t ht
  have htH : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
  refine ⟨x, hx, fun r' hs => ?_, fun e' he => ?_, fun n' hn => ?_, J.repOKA ht, hrw, ?_,
    J.onCore_single hCs h1 ht⟩
  · have e1 : L.mem s (Fl4ProofsA64.P1.stA t) = sched.TS_BLOCKED_ON_REPLY := by
      apply UScalar.eq_of_val_eq
      show (L.mem s (Fl4ProofsA64.P1.stA t)).val = _
      rw [hrel.st, hs]; unfold sched.TS_BLOCKED_ON_REPLY; rfl
    obtain ⟨hin, back⟩ := J.blkA.2.2.1.2.1.reply t htH e1
    have hiR : L.mem s (tReplyA t) ∈ Rp := J.ipcHeapCov.reply _ hin
    obtain ⟨xr, hkr, hb⟩ := J.ep.reply _ hiR
    have er : specPtr (L.mem s (tReplyA t)) = r' := hrel.reply r' hs
    have t0 : t ≠ 0#u64 := J.sr.place.nz t _ ((J.sr.thT t).2 ht)
    have back' : L.mem s (Endp.rTcbA (L.mem s (tReplyA t))) = t := back
    exact ⟨_, hiR, er, xr, by rw [← er]; exact hkr, by rw [hb, back', optRef_ne t0], J.scCov.reply _⟩
  · exact J.blkQ.ep t ht x hx e' he
  · obtain ⟨a1, y, q, hy, hq, hm⟩ := J.blkQ.ntfn t ht x hx n' hn
    refine ⟨a1, y, hy, ?_⟩
    rw [hq]
    simpa only [Fl4SpecA64.Ntfn.ntfnQueue] using hm
  · obtain ⟨x', hx', -, hrv⟩ := J.j.2.1.tcb t ht
    have e := hx'.symm.trans hx
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at e
    subst e
    rw [hrv, hrw]
    simp [optRefA]

/-- A `SchedStepNWA` step keeps every TCB's VCPU word. -/
theorem JStage3TA.stepNW_vcA [J7PpA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {s' : S}
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) {u : U64} (hu : u ∈ Z.T) :
    L.mem s' (wa u 3664#u64) = L.mem s (wa u 3664#u64) := by
  have huH : u ∈ H.tcbs := by rw [J.tcbs]; exact hu
  have hfit := (J.sr.core.tcbs u hu).fits
  have hv : (wa u 3664#u64).val = u.val + 3664 := by
    rw [wa_valm]; exact Nat.mod_eq_of_lt (by simp; omega)
  refine w.mem_eq (field_aligned (J.sr.core.tcbs u hu) (by simp) (by simp)) (fun h => ?_)
  rcases h with (hm | ⟨v, hv', h1, h2, h3, -⟩) | hipc
  · exact J.tcbWord_offMA hu (by simp) (by simp) hm
  · by_cases e : v = u
    · subst e; exact h3 rfl
    · have := J.sr.place.apart v u .tcb .tcb ((J.sr.thT v).2 hv') ((J.sr.thT u).2 hu) e
      have hsz : ObjKindA.size .tcb = 4096 := rfl
      omega
  · exact J.ipc_off_hobjA (v := u) (kv := .tcb) huH (by simp)
      ⟨by omega, by simp only [HKind.bits]; omega⟩ hipc

set_option maxHeartbeats 3200000 in
/-- **The Thread finaliser's middle at the record** (module docstring). -/
theorem JStage3TA.thrMid_recA {ar : machine.Arch A} [J7PpA st J7] [J7PpKA st J7]
    (J : JStage3TA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) J7 s a σ m)
    (hQ7 : ∀ Q Rl, J7 { Z with Q := Q, R := Rl } = J7 Z)
    (hA : P0.ArchTotal ar) (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes)
    (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = Fl4SpecA64.MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {t : U64} (ht : t ∈ Z.T) (hti : specPtr t ≠ σ.idleThread) (hidles : ∀ c < n, m.idleThreadOf c ≠ specPtr t)
    (hrw : L.mem s (runVcpuA t) = 0#u64) :
    (do
      let s4 ← timer.remove st s t
      let r ← (do
        let i ← obj.Tcb.sc st t s4
        let b ← obj.Sc.is_null i
        if b then ok (s4, a) else do
          let s6 ← schedcontext.unbind_tcb st s4 i
          let i1 ← obj.Sc.yield_from st i s6
          let b1 ← obj.Tcb.is_null i1
          if b1 then ok (s6, a) else schedcontext.complete_yield_to st ar s6 a i1)
      sched.suspend st ar r.1 r.2 t) ⦃ r =>
      r.2 = a ∧ ∃ (σ5 σ6 : Fl4SpecA64.State Unit) (Q : U64 → U64 → List U64) (R : U64 → List U64)
        (Ac' : Set U64) (stack' : U64 → List U64),
        ((), σ5) ∈ (unbindFromSc (Z := Unit) (specPtr t) σ).1 ∧ SchedFrameA σ σ5 ∧
        (fl4CancelRun (Z := Unit) (specPtr t) >>= fun _ => Fl4SpecA64.suspend (specPtr t)) σ5 =
          ({((), σ6)}, False) ∧
        JStage3TA st AR { Z with Q := Q, R := R } H OS U Ac' Pp Tb Lv ia ie N E Rp Bf stack' κ n (J5A st) J7
          r.1 a σ6 m ∧
        OSKeep st OS s r.1 ∧ L.ksb r.1 = L.ksb s ∧ L.cpu r.1 = L.cpu s ∧ SchedFrameA σ σ6 ∧
        (∃ y, σ6.kheap (specPtr t) = some (.tcb y) ∧ y.tcbState = .inactive) ∧
        (∀ u ∈ Z.T, L.mem r.1 (wa u 3664#u64) = L.mem s (wa u 3664#u64)) ∧
        (∀ R7 : Set U64 → JSlotA S, J7 = J7LA st R7 → Std6KeepA st Z H OS Bf s σ r.1 σ6) ⦄ := by
  refine WP.spec_bind (J.timerRm_recA ht) ?_
  rintro s4 ⟨J4, w4, osk4, tk4⟩
  refine WP.spec_bind (J4.thrSc_recA hQ7 hA hCs h1 hmax htu ht hti) ?_
  rintro ⟨s5, a5⟩ ⟨ea5, σ5, Q, R, Ac', yf, d, m5, J5', w5, osk5, F5, id5, -, tw5⟩
  dsimp only at ea5 J5' w5 osk5 tw5 ⊢
  subst ea5
  have rw5 : L.mem s5 (runVcpuA t) = 0#u64 := by
    have e1 := tk4 t ht 3672#u64 (by simp) (by simp) (Or.inr (by simp))
    have e2 := tw5 t ht 3672#u64 (by simp) (by simp) (by simp)
    unfold runVcpuA at hrw ⊢
    rw [e2, e1]; exact hrw
  obtain ⟨x5, X⟩ := J5'.suspReadyA hCs h1 ht rw5
  have hQ7' : ∀ Q' Rl', J7 { ({ Z with Q := Q, R := R } : XSetsA) with Q := Q', R := Rl' } =
      J7 { Z with Q := Q, R := R } := fun Q' Rl' => (hQ7 Q' Rl').trans (hQ7 Q R).symm
  refine WP.spec_mono (J5'.suspend_recA (J.curCore_lt hCs) hmb hmax htu ht X hQ7' (by rw [id5]; exact hti)
    hidles) ?_
  rintro ⟨s6, a6⟩ ⟨ea6, σ6, stack', Q', Rl', sp6, w6, F6, osk6, hy6, J6, -⟩
  dsimp only at ea6 sp6 w6 F6 osk6 hy6 J6 ⊢
  rw [ea6] at J6
  refine ⟨ea6, σ5, σ6, Q', Rl', Ac', stack', m5, F5, sp6, J6, OSKeep.transA osk4 (OSKeep.transA osk5 osk6),
    w6.1.trans (w5.1.trans w4.1), w6.2.1.trans (w5.2.1.trans w4.2.1), PreO.trans F5 F6, hy6, fun u hu => ?_, fun R7 e => by
      subst e
      exact fun {_} sub h => (Std6GA.schedStepA J5' ((Std6GA.schedStepA J4 (Std6GA.schedStepA J h sub w4 osk4
        (⟨SpecSchedA.refl _, SSzA.refl _, rfl⟩)) sub w5 osk5 F5).ghostA Z.G Q R Z.hw) sub w6 osk6 F6).ghostA Z.G Z.Q Z.R Z.hw⟩
  rw [J5'.stepNW_vcA w6 hu, tw5 u hu 3664#u64 (by simp) (by simp) (by simp),
    tk4 u hu 3664#u64 (by simp) (by simp) (Or.inr (by simp))]

end

end

end Fl4ProofsA64.P3
