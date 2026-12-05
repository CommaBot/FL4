import Fl4ProofsA64.P3.ScDomainA
import Fl4ProofsA64.P3.SpecFrameSchedA
import Fl4ProofsA64.P3.ScDomKeepA

/-!
The choose-new-thread phase with the domain advance (split from `P3/ScDomainA`, which `P3/Stage3A` imports for
`NdOKA`, so that it need not import `P3/SpecFrameSchedA`). The roots premise sees the spec frame `SchedFrameA` of the
domain step.
-/

open Aeneas Aeneas.Std Result fl4_core_a64

namespace Fl4ProofsA64.P3.Sched

open Fl4SpecA64 Fl4Spec Fl4ProofsA64.P1 Fl4ProofsA64.P3

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]

/-- The domain row and architecture reads are consumed at the actual
choose-new phase. If domain time is zero, root selection sees the domain
successor, including its updated time and timer request. -/
theorem schedule_choose_new_refinesA {Z : XSetsA} {m : McState} {κ : U64 → U64}
    {s : S} {σ : State Unit} {a : A} {AR : A → HwRootA → Prop}
    (H : YieldQueueRelA (st := st) Z m κ s σ) (P : ArchSwFA st ar)
    (N : NdOKA (st := st) s σ)
    (roots : ∀ s1 σ1,
      YieldQueueRelA (st := st) Z m κ s1 σ1 → MFrDA (st := st) Z m s s1 σ σ1 → SchedFrameA σ σ1 →
      JAtZAX (L := L) AR Z s1 a σ1 m ∧ VsRootOKA σ1 ∧ IdleVtA σ1 ∧
      L.mem s1 (affA (L.idleW s1)) = L.cpu s1 ∧ ArchRestA (L := L) Z s1) :
    sched.schedule_choose_new_thread st ar s a ⦃ r => ∃ τ Q writes,
      fl4ChooseNewThread (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ = ({((), τ)}, False) ∧
      P.rootWrites a r.2 (L.cpu s).val writes ∧
      YieldQueueRelA (st := st) {Z with Q := Q, curOf := Function.update Z.curOf m.curCore τ.curThread}
        m κ r.1 τ ∧ MFrDA (st := st) Z m s r.1 σ τ ∧
      (NdOKA (st := st) s σ → NdOKA (st := st) r.1 τ) ⦄ := by
  unfold sched.schedule_choose_new_thread sched.domain_time
  rw [eq_of_spec_fd (obj.ks_get.spec s _), bind_ok,
    show layout.ks.DOMAIN_TIME = 16#u64 from by unfold layout.ks.DOMAIN_TIME; rfl]
  let word := L.mem s (wa (L.ksb s) 16#u64)
  have wordEq : word = 0#u64 ↔ σ.domainTime = 0 := by
    rw [H.sched.rest.domTime]
    exact ⟨congrArg UScalar.bv, eq_of_bv⟩
  change (Std.bind (if word = 0#u64 then sched.next_domain st s else ok s)
    (fun s' => sched.choose_thread st ar s' a)) ⦃ _ ⦄
  have choose (s1 : S) (σ1 : State Unit) (R : YieldQueueRelA (st := st) Z m κ s1 σ1)
      (frame : MFrDA (st := st) Z m s s1 σ σ1)
      (domain : (NonDet.when (σ.domainTime = 0) (fl4NextDomain layout.NUM_DOMAIN_SCHEDULES.val)) σ =
        ({((), σ1)}, False))
      (nd : NdOKA (st := st) s σ → NdOKA (st := st) s1 σ1) :
      sched.choose_thread st ar s1 a ⦃ r => ∃ τ Q writes,
        fl4ChooseNewThread (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val σ = ({((), τ)}, False) ∧
        P.rootWrites a r.2 (L.cpu s).val writes ∧
        YieldQueueRelA (st := st) {Z with Q := Q, curOf := Function.update Z.curOf m.curCore τ.curThread}
          m κ r.1 τ ∧ MFrDA (st := st) Z m s r.1 σ τ ∧ (NdOKA (st := st) s σ → NdOKA (st := st) r.1 τ) ⦄ := by
    have stepped : SchedFrameA σ σ1 := by
      by_cases z : σ.domainTime = 0
      · rw [NonDet.when, if_pos z] at domain
        exact (inferInstance : SPresInst (fl4NextDomain (Z := Unit) layout.NUM_DOMAIN_SCHEDULES.val)).pres σ ((), σ1)
          (by rw [domain]; exact Set.mem_singleton _)
      · rw [NonDet.when, if_neg z] at domain
        have e : σ1 = σ :=
          (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst domain))).2.symm
        rw [e]
        exact PreO.refl σ
    obtain ⟨J, V, I, localIdle, T⟩ := roots s1 σ1 R frame stepped
    have K := (nd N).kroot
    refine WP.spec_mono (choose_thread_refinesA R J P V I ⟨T, K⟩ (J.1.idleT _ R.sched.sch.cpuCs) localIdle) ?_
    rintro r ⟨τ, Q, abs, trace, related, after⟩
    rw [frame.wr.2.1] at trace
    refine ⟨τ, Q, _, ?_, trace, related, frame.transA after rfl rfl,
      fun N0 => NdOKA.keepF (st := st) (nd N0) (domKeep_ofQA _ abs) R.sched.toSchedSRN after⟩
    unfold fl4ChooseNewThread
    rw [nd_gets_bindSc, nd_bind_oneSc domain]
    exact abs
  by_cases h : word = 0#u64
  · rw [if_pos h]
    refine WP.spec_bind (next_domain_refinesA H N) ?_
    rintro s1 ⟨σ1, abs, R, frame, nd1⟩
    exact choose s1 σ1 R frame (by rw [NonDet.when, if_pos (wordEq.1 h)]; exact abs) (fun _ => nd1)
  · rw [if_neg h, bind_ok]
    exact choose s σ H (MFrDA.refl _ _ _ _) (by rw [NonDet.when, if_neg (mt wordEq.2 h)]; rfl) id

end

end Fl4ProofsA64.P3.Sched
