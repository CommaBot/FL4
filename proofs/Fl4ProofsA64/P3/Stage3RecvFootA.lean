/-
P3 (aarch64, A64-P3 Stage-3 integration, D8/T1 step 2): **the write footprints of the bound-notification receive
arms** (`EpRecvBndA`).

* **`complete_signal_footF`**: `notification.complete_signal` on an active notification writes `FpNA`: the two prefix
  writes (the badge register, the notification state word: `NWrite`) and the scheduler tail (`SchedFootNA.completeTail`
  at the state after the prefix, transported back along `SSzA`).
* **`rcv_body_completeAF`**: the same for `rcvBodyA` with an active bound notification.
* **`take_reply_cancelAF`**: `take_reply` of a reply linked to another thread: the `cancel_ipc` footprint
  (`cancel_ipc_footA`), as `WritesIn (CancelWA …)`, together with the posts of `take_reply_cancelA`.

The ratified statements are unchanged. No named premise.
-/
import Fl4ProofsA64.P3.EpRecvBndA
import Fl4ProofsA64.P3.CancelIpcFootA
import Fl4ProofsA64.P3.NtfnWakeFootA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {N T : Set U64}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- **The footprint of `complete_signal` on an active notification** (module docstring). -/
theorem complete_signal_footF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {n : U64} (hn : n ∈ N) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge} (hact : x.ntfnObj = .activeNtfn b0)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hNQ : NotQueued σ (specPtr t)) (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) :
    notification.complete_signal st ar s a n t ⦃ r => FpNA st N T Wr σ s r.1 ⦄ := by
  obtain ⟨e1, e2, hR2, hW, hS⟩ := recv_active_prefix (st := st) hP hR ht hn hk hact hkt
  have hnt : specPtr n ≠ specPtr t := by intro e; rw [e, hkt] at hk; cases hk
  have hSR2 := hH.stable _ _ _ _ hSR hW hS (Endp.NoBlockE.recvPrefix hkt hnt _ _ _)
  have hx := hR.at_ntfn hn hk
  have hloc := recv_prefix_local hO hR hR2 hSR hSR2 ht hn hk hkt hnt hon hdl
  have hRun2 : ∀ z, (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
      (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))).kheap (specPtr t) = some (.tcb z) →
      Fl4SpecA64.runnable z.tcbState = true := by
    intro y hy
    simp only [updK_kheap, Function.update_apply, Ne.symm hnt, ↓reduceIte] at hy
    cases hy; exact hRun xt hkt
  have hsa : stOf (L.mem s) n = obj.NTFN_ACTIVE := stOf_active hx.obj hact
  have ht0 : t ≠ 0#u64 := fun e => (hP.tcb t ht).ne0 (by rw [e]; rfl)
  have hz : SSzA σ (updK (updK σ (specPtr t) (.tcb (setReg xt Fl4SpecA64.badge_register b0))) (specPtr n)
      (.notification (Fl4SpecA64.ntfnObjUpdate (fun _ => .idleNtfn) x))) :=
    (Endp.ssz_updK_tcb σ _ _).trans (ssz_updK_ntfn _ _ _)
  unfold notification.complete_signal
  step with obj.Tcb.is_null.spec as ⟨b, b_post⟩
  simp only [b_post, ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Ntfn.state.spec as ⟨i, i_post⟩
  rw [i_post, epState_eq, hsa]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Ntfn.badge.spec as ⟨b1, b1_post⟩
  step with Endp.obj.Tcb.set_reg.spec as ⟨s1, s1_post⟩
  step with obj.Ntfn.set_state.spec as ⟨s2, s2_post⟩
  subst_vars
  refine WP.spec_mono (hF.completeTail _ a _ t n hR2 hSR2 ht hn hNQ hRun2 hloc.1 hloc.2) ?_
  intro r hw
  exact FpNA.trans hF.back (FpNA.of_nw hW) hz (FpNA.of_wr hw)


end

end

end Fl4ProofsA64.P3.Notif

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- **The body with an active bound notification, with its write footprint** (`rcv_body_completeA`). -/
theorem rcv_body_completeAF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hF : SchedFootNA st ar N T SR DL Wr) (hP : NPlaced T N)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {n : U64} (hn : n ∈ N)
    (hb : xt.tcbBoundNotification = some (specPtr n)) {x : Fl4SpecA64.Notification}
    (hk : σ.kheap (specPtr n) = some (.notification x)) {b0 : Fl4SpecA64.Badge}
    (hact : x.ntfnObj = .activeNtfn b0) (hNQ : NotQueued σ (specPtr t))
    (hRun : ∀ x, σ.kheap (specPtr t) = some (.tcb x) → Fl4SpecA64.runnable x.tcbState = true)
    (hon : L.mem s (affA t) = L.cpu s) (hdl : DL s n) (e : U64) (blk : Bool) (rv : U64) :
    rcvBodyA st ar s a t e blk rv ⦃ fun r => FpNA st N T Wr σ s r.1 ⦄ := by
  obtain ⟨hn0, hmn⟩ := bound_wordA (hRE.at_tcb ht hkt) hb
  exact rcv_body_actA hn0 hmn (stOf_active (hRN.at_ntfn hn hk).obj hact)
    (complete_signal_footF hH hO hF hP s a σ hRN hSR ht hn hk hact hkt hNQ hRun hon hdl)

/-- **`take_reply` of a reply linked to another thread, with the `cancel_ipc` footprint** (`take_reply_cancelA`). -/
theorem take_reply_cancelAF (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t rv : U64} {b : Bool}
    (hi0 : L.mem s (rTcbA rv) ≠ 0#u64) (hit : L.mem s (rTcbA rv) ≠ t)
    (hc : CancelOKA N T E (L.mem s) σ (L.mem s (rTcbA rv)))
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    endpoint.take_reply st ar s a t (.Reply rv b) ⦃ r => r.1 = rv ∧ r.2.2 = a ∧ ∃ σ1,
      Fl4SpecA64.cancelIpc (Z := Unit) (specPtr (L.mem s (rTcbA rv))) σ = ({((), σ1)}, False) ∧
      NtfnStateRel N T (L.mem r.2.1) σ1 ∧ EpStateRel T E R Bf (L.mem r.2.1) σ1 ∧ SR r.2.1 σ1 ∧
      WritesIn st s r.2.1 (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ⦄ := by
  obtain ⟨hiT, x, hki, hnr, hE, hN, hrep⟩ := hc
  simp only [endpoint.take_reply]
  step with obj.Reply.tcb.spec as ⟨i, hi⟩
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  subst hi
  simp only [hbn, hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [tcb_ne_eqA]
  apply spec_ok_bindA
  simp only [hit, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
  refine WP.spec_bind (WP.spec_and
    (cancel_ipc_rel hH hO.scheduleTcb hOE hP s a σ hRN hRE hSR hiT hki hnr hE hN hrep)
    (cancel_ipc_footA hP s a σ hRN hRE hiT hki hnr hE hN hAct)) ?_
  rintro ⟨s1, a1⟩ ⟨⟨ha, σ1, h1, h2, h3, h4⟩, hw⟩
  exact (WP.spec_ok _).2 ⟨rfl, ha, σ1, h1, h2, h3, h4, hw⟩

end

end

end Fl4ProofsA64.P3.Endp
