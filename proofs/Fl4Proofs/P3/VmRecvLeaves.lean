/-
P3 (line mmuAD, Stage 3 step 3.1, `RecvSenderPrefixes`): **the sender-transfer leaves at `VmEptState`**.

* `VmEptState.recvLeafBasic`: `(SendOK · rc)` (no reply pushed): `JAtZB.recvSendJXFB` (P3/VmRecvFootB).
* `VmEptState.recvLeafPush`: `(PushOK · rc)`: at a resumed entry `JAtZB.recvSendP0XFB`; at a pending reschedule
  `recvSendPJGFB`/`FPJGFB` (head sender without an SC) or `recvSendPDJFB`/`FPDJFB` (P3/VmRecvFootC; the sender donates its SC).
* `VmEptState.recvLeafTimeout`: `TmoOK`: `JAtZB.recvSendFPTJFB` (reply pushed) or `FTJFB` (P3/VmRecvFootD).
* `VmEptState.recvSenderLeaves` assembles the three, and `VmEptState.recvSenderPrefixes` is the producer of
  `RecvSenderPrefixes`.

[P] `P0.ArchTotal`, `maxTicksToUs` (`hmax`) and `ticks_to_us` (`htu`), as in the native twins. No other named premise.
-/
import Fl4Proofs.P3.VmRecvFootB
import Fl4Proofs.P3.VmRecvFootC
import Fl4Proofs.P3.VmRecvFootD
import Fl4Proofs.P3.VmRecvFootX
import Fl4Proofs.P3.VmRecvFootXT
import Fl4Proofs.P3.VmEntryS3RecvEndpoint
import Fl4Proofs.P3.VmRecvFoot2
open Aeneas Aeneas.Std Result

namespace Fl4Proofs.P3

open fl4_core Classical Fl4Proofs.P3.Vs Fl4Proofs.P1 Fl4Proofs.P3.Notif
  Fl4Proofs.P3.Endp Fl4Proofs.P3.Ipc Fl4Proofs.P3.Sched

noncomputable section

variable {S : Type} {st : machine.Store S} [L : P1.LawfulStore st] {A : Type} {arI : machine.Arch A}
variable {AR : A → Fl4Spec.Cr3 → Prop} {V X : Set U64} {XL : U64 → Nat}
variable {Z : XSets} {H : P1.Heap} {Cs Ac : Set U64} {Lst : U64 → List U64} {D : Set U64}
variable {s : S} {a : A} {σ : Fl4Spec.State Unit}

set_option maxHeartbeats 8000000 in
/-- **The basic sender-transfer leaf** (module docstring). -/
theorem VmEptState.recvLeafBasic [VxE Z]
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (ct e cb : U64) (sd g gr blocking : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap) :
    RecvFromSenderFor (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc' (fun x => SendOK x rc) := by
  intro r head queue sender receiver pl ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr hok
  refine WP.spec_mono (JAtZB.recvSendJXFB (L := L) J.1.1 ht hkt hrun (hnr receiver hkt) hcur he hk hks cb sd true g gr
    hra hok cb.bv (rightsOf sd true g gr)) ?_
  rintro out ⟨z, hz, hF⟩
  exact ⟨z, hz, J.recvFootV hF⟩

set_option maxHeartbeats 8000000 in
/-- **The pushed-reply sender-transfer leaf** (module docstring). -/
theorem VmEptState.recvLeafPush [VxE Z] (hAT : P0.ArchTotal arI)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (ct e cb : U64) (sd g gr blocking : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap) :
    RecvFromSenderFor (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc' (fun x => PushOK x rc) := by
  intro r head queue sender receiver pl ht he hh hcur hkt hrun hact hnq hnrl hhead hk hks hss hnr hra hHd hHr hok
  have hnqc : ∀ dm p, σ.curThread ∉ σ.readyQueues dm p := by rw [hcur]; exact hnq
  have hbN := hnr receiver hkt
  obtain ⟨hrn, hyes, hcase⟩ := hok
  have hrv0 : r ≠ 0#u64 := by
    rcases hra with ⟨h1, -, -⟩ | ⟨_, _, _, _, hr, -⟩
    · exact absurd h1 hrn
    · exact (J.1.1.rp.align r hr).2.1
  have hcov := (J.1.1.recvCov_ofW (P1.WritesIn.refl s _) he hHd hHr hra).2 hrv0
  have hti : σ.curThread ≠ σ.idleThread := by
    intro h
    obtain ⟨x, hkx, -, hxs', -⟩ := J.1.1.act.2
    rw [← h, hcur, hkt] at hkx
    cases hkx
    rw [hxs'] at hrun
    simp [Fl4Spec.runnable] at hrun
  rcases hact with hres | hcn | ⟨u, hu, hne⟩
  · refine WP.spec_mono (JAtZB.recvSendP0XFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur ⟨hti, hres⟩ hnqc he hk hks cb sd true g gr
      hra hcov ⟨hrn, hyes, hcase⟩ cb.bv (rightsOf sd true g gr)) ?_
    rintro out ⟨z, hz, hF⟩
    exact ⟨z, hz, J.recvFootV hF⟩
  · by_cases hnd : sender.tcbSchedContext = none ∨ receiver.tcbSchedContext ≠ none
    · have hAct : σ.schedulerAction = .resumeCurThread ∨ (σ.schedulerAction = .chooseNewThread ∧ ct.bv ∉ σ.releaseQueue ∧
          (sender.tcbSchedContext = none ∨ receiver.tcbSchedContext ≠ none)) := Or.inr ⟨hcn, hnrl, hnd⟩
      rcases hcase with ⟨hfs, hcl⟩ | ⟨f, hft, hto⟩
      · refine WP.spec_mono (JAtZB.recvSendPJGCFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hfs hAct
          cb sd true g gr hra hcov hcl hyes hrn cb.bv (rightsOf sd true g gr)) ?_
        rintro out ⟨z, hz, hF⟩
        exact ⟨z, hz, J.recvFootV hF⟩
      · refine WP.spec_mono (JAtZB.recvSendFPJGCFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hft hto hAct
          cb sd true g gr hra hcov hyes hrn cb.bv (rightsOf sd true g gr)) ?_
        rintro out ⟨z, hz, hF⟩
        exact ⟨z, hz, J.recvFootV hF⟩
    · rw [not_or, not_not] at hnd
      obtain ⟨hsn, hxtn⟩ := hnd
      obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists'.1 hsn
      obtain ⟨y0, m0, hky, -⟩ := J.1.1.inv.back head.bv sender p0 hks hp0
      obtain ⟨p, hpC, rfl⟩ := J.1.1.obj.sc _ y0 m0 hky
      rcases hcase with ⟨hfs, hcl⟩ | ⟨f, hft, hto⟩
      · refine WP.spec_mono (JAtZB.recvSendPDJFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hfs hpC hp0
          hxtn hcn hnrl cb sd true g gr hra hcov hcl hyes hrn cb.bv (rightsOf sd true g gr)) ?_
        rintro out ⟨z, hz, hF⟩
        exact ⟨z, hz, J.recvFootV hF⟩
      · refine WP.spec_mono (JAtZB.recvSendFPDJFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hft
          (fun b0 e0 => hsn (hto b0 e0)) hpC hp0 hxtn hcn hnrl cb sd true g gr hra hcov hyes hrn
          cb.bv (rightsOf sd true g gr)) ?_
        rintro out ⟨z, hz, hF⟩
        exact ⟨z, hz, J.recvFootV hF⟩
  · have hAct : ∃ u, σ.schedulerAction = .switchThread u ∧ u ≠ ct.bv := ⟨u, hu, hne⟩
    rcases hcase with ⟨hfs, hcl⟩ | ⟨f, hft, hto⟩
    · refine WP.spec_mono (JAtZB.recvSendPJGMFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hfs hAct
        cb sd true g gr hra hcov hcl hyes hrn cb.bv (rightsOf sd true g gr)) ?_
      rintro out ⟨z, hz, hF⟩
      exact ⟨z, hz, J.recvFootV hF⟩
    · refine WP.spec_mono (JAtZB.recvSendFPJGMFB (L := L) hAT J.1.1 ht hkt hrun hbN hcur hti hnqc he hk hks hft hto hAct
        cb sd true g gr hra hcov hyes hrn cb.bv (rightsOf sd true g gr)) ?_
      rintro out ⟨z, hz, hF⟩
      exact ⟨z, hz, J.recvFootV hF⟩

set_option maxHeartbeats 8000000 in
/-- **The timeout-fault sender-transfer leaf** (module docstring). -/
theorem VmEptState.recvLeafTimeout [VxE Z] (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (ct e cb : U64) (sd g gr blocking : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap) :
    RecvFromSenderFor (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc' TmoOK := by
  intro r head queue sender receiver pl ht he hh hcur hkt hrun hact0 hnq hnrl hhead hk hks hss hnr hra hHd hHr hok
  obtain ⟨⟨bb, hft⟩, hsn⟩ := hok
  have hbn := hnr receiver hkt
  by_cases hp : rc ≠ .Null ∧ ∀ e' dd, sender.tcbState = .blockedOnSend e' dd →
      dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true
  · have hrv0 : r ≠ 0#u64 := by
      rcases hra with ⟨h1, -, -⟩ | ⟨_, _, _, _, hr, -⟩
      · exact absurd h1 hp.1
      · exact (J.1.1.rp.align r hr).2.1
    have hcov := (J.1.1.recvCov_ofW (P1.WritesIn.refl s _) he hHd hHr hra).2 hrv0
    have hnqc : ∀ dm p, σ.curThread ∉ σ.readyQueues dm p := by rw [hcur]; exact hnq
    have hti : σ.curThread ≠ σ.idleThread := by
      intro h
      obtain ⟨x, hkx, -, hxs', -⟩ := J.1.1.act.2
      rw [← h, hcur, hkt] at hkx
      cases hkx
      rw [hxs'] at hrun
      simp [Fl4Spec.runnable] at hrun
    rcases hact0 with h | h | ⟨u, hu, hne⟩
    · refine WP.spec_mono (JAtZB.recvSendFPTJFB (L := L) hAT hmax htu J.1.1 ht hkt hrun hbn hcur hti hnqc he hk hks hft hsn
        (Or.inl h) cb sd true g gr hra hcov hp.2 hp.1 cb.bv (rightsOf sd true g gr)) ?_
      rintro out ⟨z, hz, hF⟩
      exact ⟨z, hz, J.recvFootV hF⟩
    · refine WP.spec_mono (JAtZB.recvSendFPTJFB (L := L) hAT hmax htu J.1.1 ht hkt hrun hbn hcur hti hnqc he hk hks hft hsn
        (Or.inr ⟨h, hnrl⟩) cb sd true g gr hra hcov hp.2 hp.1 cb.bv (rightsOf sd true g gr)) ?_
      rintro out ⟨z, hz, hF⟩
      exact ⟨z, hz, J.recvFootV hF⟩
    · refine WP.spec_mono (JAtZB.recvSendFPTJMFB (L := L) hAT hmax htu J.1.1 ht hkt hrun hbn hcur hti hnqc he hk hks hft hsn
        ⟨u, hu, hne⟩ cb sd true g gr hra hcov hp.2 hp.1 cb.bv (rightsOf sd true g gr)) ?_
      rintro out ⟨z, hz, hF⟩
      exact ⟨z, hz, J.recvFootV hF⟩
  · refine WP.spec_mono (JAtZB.recvSendFTJFB (L := L) hAT hmax htu J.1.1 ht hkt hrun hbn hcur he hk hks hft hsn
      cb sd true g gr hra (noPush_of hp) cb.bv (rightsOf sd true g gr)) ?_
    rintro out ⟨z, hz, hF⟩
    exact ⟨z, hz, J.recvFootV hF⟩

/-- **The three sender-transfer leaves** (module docstring). -/
theorem VmEptState.recvSenderLeaves [VxE Z] (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (J : VmEptState (L := L) arI V X XL AR Z H Cs Ac Lst D s a σ)
    (ct e cb : U64) (sd g gr blocking : Bool) (rc : capability.Cap) (rc' : Fl4Spec.Cap) :
    RecvSenderLeaves (L := L) arI AR Z s a σ ct e cb sd g gr blocking rc rc' :=
  ⟨J.recvLeafBasic ct e cb sd g gr blocking rc rc', J.recvLeafPush hAT ct e cb sd g gr blocking rc rc',
    J.recvLeafTimeout hAT hmax htu ct e cb sd g gr blocking rc rc'⟩

/-- **The producer of `RecvSenderPrefixes`** (module docstring): the leaves hold at any `VmEptState`. -/
theorem recvSenderPrefixes (hAT : P0.ArchTotal arI) (hmax : Fl4Spec.maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ (a : A) v, arI.ticks_to_us a v ⦃ r => r.bv = Fl4Spec.ticksToUs v.bv ⦄)
    (H : P1.Heap) (Cs : Set U64) (s : S) (a : A) (σ : Fl4Spec.State Unit) (ct e cb : U64) (sd g gr blocking : Bool)
    (rc : capability.Cap) (rc' : Fl4Spec.Cap) :
    RecvSenderPrefixes (L := L) arI AR H Cs s a σ ct e cb sd g gr blocking rc rc' :=
  fun _ _ _ _ _ _ _ _ _ a' _ _ J => J.recvSenderLeaves hAT hmax (htu a') ct e cb sd g gr blocking rc rc'

end

end Fl4Proofs.P3
