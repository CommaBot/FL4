/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the write footprint of `send_signal_idle_bound_recv`**
(`IpcCancelA`; the notification is idle and its bound TCB is blocked on a receive: the receive is cancelled, then the
TCB is woken).

* **`send_signal_idle_bound_recvF`**: the posts of `send_signal_idle_bound_recv` and
  `WritesIn s r.1 (EWrite ∨ NWrite ∨ Wr σ s ∨ action word)`: `cancel_ipc_footA` (the endpoint code's words, the
  notification code's words, the action word) followed by `wake_refinesF` (`FpNA`), joined by `FpNA.trans`-style
  transport of `Wr` along `SSzA σ σ1` (`cancelIpc_recv_out`: every SC of the post state is one of the pre-state).
  `Bf` stays generic: `EWrite` keeps its `BufW Bf` disjunct, which a consumer maps to the buffer words
  (`Stage3BufWrA`) or to `∅`.

No named premise.
-/
import Fl4ProofsA64.P3.Stage3NtfnFootA
import Fl4ProofsA64.P3.NtfnWakeFootA
import Fl4ProofsA64.P3.CancelIpcFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Sched Endp

noncomputable section

section
open Fl4SpecA64
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- **Idle, bound TCB blocked on a receive, with its write footprint** (module docstring). -/
theorem send_signal_idle_bound_recvF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hF : SchedFootNA st ar N T SR DL Wr)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : Fl4SpecA64.ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb tcb))
    (hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = true)
    (hrep : RepOKA σ t) (heE : L.mem s (tBlockA (L.mem s (nBoundA n))) ∈ E)
    (hz : ∀ e', Fl4SpecA64.epBlocked tcb.tcbState = some e' →
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue) (badge : U64)
    (hon : L.mem s (affA (L.mem s (nBoundA n))) = L.cpu s) (hdl : DL s n)
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧
        SR r.1 σ' ∧ WritesIn st s r.1 (fun b => EWrite T E R Bf b ∨ NWrite N T b ∨ Wr σ s b ∨
          b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
  subst hbt
  have hiT := hx.bound_mem hb0
  have hy := hR.at_tcb hiT hkt
  have hs3 : L.mem s (stA (L.mem s (nBoundA n))) = sched.TS_BLOCKED_ON_RECV := by
    have h3 := hy.st
    rw [tsVals.2.2.1]
    apply UScalar.eq_of_val_eq
    revert hrb h3
    cases tcb.tcbState with
    | ext e => cases e <;> simp [tsCode, Fl4SpecA64.receiveBlocked]
    | _ => simp [tsCode, Fl4SpecA64.receiveBlocked]
  unfold notification.send_signal
  step with obj.Ntfn.state.spec as ⟨ns, hns⟩
  have hIdle : ns = obj.NTFN_IDLE := by rw [hns]; exact stOf_idle hx.obj hidle
  simp only [hIdle, ↓reduceIte]
  step with obj.Ntfn.bound_tcb.spec as ⟨i, hi⟩
  step with obj.Tcb.is_null.spec as ⟨b, hNull⟩
  subst i
  simp only [hNull, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.state.spec as ⟨ts, hts⟩
  simp only [hts, hs3, ↓reduceIte]
  have hnr : ∀ r, tcb.tcbState ≠ .blockedOnReply r := by
    intro r h; rw [h] at hrb; simp [Fl4SpecA64.receiveBlocked] at hrb
  refine WP.spec_bind (WP.spec_and
    (cancelIpc_of_rel hH hO.scheduleTcb hOE hP s a σ hR hRE hSR hiT hkt hrb hrep heE hz)
    (cancel_ipc_footA hP s a σ hR hRE hiT hkt hnr (fun e' hb' => ⟨heE, hz e' hb'⟩)
      (fun n' h => by rw [h] at hrb; cases hrb) hAct)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨σ1, x1, hc, hR1, -, hSR1, hk1, hin, hrb1⟩, hwc⟩
  have hspec : Fl4SpecA64.sendSignal (specPtr n) badge.bv σ = specWake (specPtr (L.mem s (nBoundA n))) (specPtr n) badge.bv σ1 := by
    unfold Fl4SpecA64.sendSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hidle, hb]
    rw [nd_bind_one (getThreadState_eq hkt)]
    simp only [hrb, ↓reduceIte]
    rw [nd_bind_one hc]
    rfl
  rw [hspec]
  have hq1 : ∀ n' ∈ N, ∀ z, σ1.kheap (specPtr n') = some (.notification z) →
      specPtr (L.mem s (nBoundA n)) ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn' z hz hm
    obtain ⟨-, h6, -⟩ := (hR1.at_ntfn hn' hz).obj.blocked hm
    have := (hR1.at_tcb hiT hk1).st
    rw [hin, h6] at this
    cases this
  obtain ⟨e, ro, d, hst⟩ : ∃ e ro d, tcb.tcbState = .blockedOnReceive e ro d := by
    generalize tcb.tcbState = ts at hrb ⊢
    cases ts <;> first | exact ⟨_, _, _, rfl⟩ | simp [Fl4SpecA64.receiveBlocked] at hrb
  obtain ⟨z, hkz, hq⟩ := hz e (by rw [hst]; rfl)
  obtain ⟨σ', x', hc', -, -, -, -, -, hsc'⟩ := cancelIpc_recv_out hkt hst hkz hq hrep
  have he : σ' = σ1 := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hc'.symm.trans hc)))
  have hssz : SSzA σ σ1 := fun q y n' h => ⟨y, hsc' q y n' (he ▸ h)⟩
  refine WP.spec_mono (wake_refinesF hH hO hF hP.n s1 a1 σ1 hR1 hSR1 hiT hn hk1 hq1 badge (Or.inr hrb1)
    (by rw [hin]; rfl) (by rw [hin]; exact fun h => by cases h)
    ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hiT hon) hR hSR hdl (cancelIpc_recv_nscK hkt hrb hc)) ?_
  rintro r ⟨hnf, σ2, hm, h1, h2, h3⟩
  refine ⟨hnf, σ2, hm, h1, h2, ?_⟩
  refine (WritesIn.trans hwc h3).mono fun b hb => ?_
  rcases hb with (hb | hb | hb) | hb | hb
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inr hb))
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl (hF.back hssz hwc.1 hb)))

end

end

end Fl4ProofsA64.P3.Notif
