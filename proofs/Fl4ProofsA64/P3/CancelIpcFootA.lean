/-
P3 (AArch64): the concrete write footprint of `ipc::cancel_ipc` (every arm but `BlockedOnReply`).

`cancel_ipc_rel` relates the operation and keeps both IPC relations and the scheduler relation
but reports no write set. **`cancel_ipc_footA`** (same hypotheses, no scheduler relation)
states `WritesIn` over `CancelWA`: the endpoint code's words (`EWrite`), the notification code's
words (`NWrite`) and the current core's action word. Combined with `cancel_ipc_rel` through
`WP.spec_and` it carries the relations that read other words across the cancellation.

* `sts_footA`: `set_thread_state t` writes `t`'s state word and the action word (P1
  `schedule_tcb_act`).

No named premise.
-/
import Fl4ProofsA64.P3.IpcCancelA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-- The words a cancellation may write (module docstring). -/
def CancelWA (N T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (ab : U64) (b : U64) : Prop :=
  EWrite T E R Bf b ∨ NWrite N T b ∨ b = ab

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- `set_thread_state t v` writes `t`'s state word and the action word. -/
theorem sts_footA (s : S) (t v : U64) (hst : Aligned (stA t))
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    sched.set_thread_state st s t v ⦃ s' => WritesIn st s s'
      (fun b => b = stA t ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) ⦄ := by
  unfold sched.set_thread_state
  refine WP.spec_bind (obj.Tcb.set_state.spec s t v) ?_
  intro s1 hs1
  rw [hs1]
  have w1 : WritesIn st s (L.wr s (stA t) v) (· = stA t) := writesIn_wr hst
  have hA : L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v)) layout.node.SCHED_ACTION =
      L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb (L.ksb_wr _ _ _), L.cpu_wr]
  refine WP.spec_mono (schedule_tcb_act (st := st) (L.wr s (stA t) v) t) ?_
  rintro s' (rfl | rfl)
  · exact w1.mono fun b h => Or.inl h
  · have w2 := writesIn_wr (st := st) (s := L.wr s (stA t) v) (v := sched.ACTION_CHOOSE_NEW)
      (show Aligned (actA (L := L) (L.wr s (stA t) v)) by
        show Aligned (L.nodeAt (L.wr s (stA t) v) (L.cpu (L.wr s (stA t) v)) layout.node.SCHED_ACTION)
        rw [hA]; exact hAct)
    exact (w1.trans w2).mono fun b h => h.elim Or.inl fun e => Or.inr (e.trans hA)

private theorem cw_e {ab b : U64} (h : EWrite T E R Bf b) : CancelWA N T E R Bf ab b := Or.inl h
private theorem cw_n {ab b : U64} (h : NWrite N T b) : CancelWA N T E R Bf ab b := Or.inr (Or.inl h)

/-- The endpoint arm's writes (after the fault clear). -/
theorem ep_arm_footA (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {e : U64} (he : e ∈ E)
    {z : Fl4SpecA64.Endpoint} (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue)
    (hR1 : EpStateRel T E R Bf (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hW1 : WritesIn st s (L.wr s (tFaultA t) 0#u64) (EWrite T E R Bf))
    (hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e) {w : U64}
    (hcase : (∃ d, x.tcbState = .blockedOnSend (specPtr e) d ∧ w ≠ sched.TS_BLOCKED_ON_RECV) ∨
      (∃ ro d, x.tcbState = .blockedOnReceive (specPtr e) ro d ∧ w = sched.TS_BLOCKED_ON_RECV))
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    epArmProg st s a t w ⦃ r => WritesIn st s r.1
      (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ⦄ := by
  unfold epArmProg
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hst := (a_st hta).1
  have hte : specPtr e ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr e) = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne hte, hkz]
  step with obj.Tcb.block_obj.spec as ⟨ep, hep⟩
  have hep' : ep = e := hep.trans hb1
  subst hep'
  refine WP.spec_bind (ep_dequeue_raw hPE _ _ hR1 he hkz1 hq) ?_
  rintro s2 ⟨-, hR2, hW2, -, -⟩
  have hW02 := WritesIn.ew hW1 hW2
  have hk2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr t) = some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_of_ne hte.symm, updK_kheap, Function.update_self]
  have hA2 : L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
    rw [nodeAt_of_ksb hW02.1, hW02.2.1]
  -- the final Inactive write from a state reached by endpoint writes
  have fin : ∀ s3 : S, WritesIn st s s3 (EWrite T E R Bf) →
      (do
        let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
        ok (s4, a)) ⦃ r => WritesIn st s r.1
          (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ⦄ := by
    intro s3 w3
    have hA3 : L.nodeAt s3 (L.cpu s3) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
      rw [nodeAt_of_ksb w3.1, w3.2.1]
    refine WP.spec_bind (sts_footA s3 t sched.TS_INACTIVE hst (by rw [hA3]; exact hAct)) ?_
    intro s4 w4
    rw [WP.spec_ok]
    refine (w3.trans w4).mono fun b h => ?_
    rcases h with h | h | h
    · exact cw_e h
    · subst h; exact cw_e (stA_ew hPE ht)
    · exact Or.inr (Or.inr (h.trans hA3))
  rcases hcase with ⟨d, hs, hwr⟩ | ⟨ro, d, hs, hwr⟩
  · simp only [hwr, ↓reduceIte, bind_ok]
    exact fin s2 hW02
  · simp only [hwr, ↓reduceIte]
    have hrec := (hR2.at_tcb ht hk2).recv (specPtr ep) ro d hs
    step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
    have hi' : i = L.mem s2 (tReplyA t) := hi
    by_cases hi0 : i = 0#u64
    · simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact fin s2 hW02
    · have hro : ro = some (specPtr i) := by rw [← hrec.1, ← hi', optRef_ne hi0]
      subst hro
      have hiR : i ∈ R := by rw [hi']; exact hrec.2 (by simp)
      have hnz : (i != 0#u64) = true := by simpa using hi0
      simp only [hnz, ↓reduceIte]
      have hal := (a_rtcb hPE hiR).1
      refine WP.spec_bind (Pₘ := fun s4 => WritesIn st s s4
        (fun b => EWrite T E R Bf b ∨ b = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ?_ ?_
      · unfold ipc.reply_unlink
        refine WP.spec_bind (obj.Reply.set_tcb.spec s2 i 0#u64) ?_
        intro s3 hs3
        rw [hs3]
        have w3 : WritesIn st s (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
          WritesIn.ew hW02 ((writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hiR, rTcbA_val i⟩))
        have hA3 : L.nodeAt (L.wr s2 (rTcbA i) 0#u64) (L.cpu (L.wr s2 (rTcbA i) 0#u64)) layout.node.SCHED_ACTION =
            L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by rw [nodeAt_of_ksb w3.1, w3.2.1]
        refine WP.spec_mono (sts_footA _ t sched.TS_INACTIVE hst (by rw [hA3]; exact hAct)) ?_
        intro s4 w4
        refine (w3.trans w4).mono fun b h => ?_
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact Or.inl (stA_ew hPE ht)
        · exact Or.inr (h.trans hA3)
      · intro s4 w4
        have hA4 : L.nodeAt s4 (L.cpu s4) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
          rw [nodeAt_of_ksb w4.1, w4.2.1]
        refine WP.spec_bind (sts_footA s4 t sched.TS_INACTIVE hst (by rw [hA4]; exact hAct)) ?_
        intro s5 w5
        rw [WP.spec_ok]
        refine (w4.trans w5).mono fun b h => ?_
        rcases h with (h | h) | h | h
        · exact cw_e h
        · exact Or.inr (Or.inr h)
        · subst h; exact cw_e (stA_ew hPE ht)
        · exact Or.inr (Or.inr (h.trans hA4))

/-- The notification arm's writes (after the fault clear). -/
theorem ntfn_arm_footA (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {n : U64} (hn : n ∈ N)
    {z : Fl4SpecA64.Notification} (hkz : σ.kheap (specPtr n) = some (.notification z))
    (hq : specPtr t ∈ z.ntfnObj.ntfnQueue) (hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = n)
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    (do
      let i ← obj.Tcb.block_obj st t (L.wr s (tFaultA t) 0#u64)
      let s2 ← notification.cancel_signal st (L.wr s (tFaultA t) 0#u64) t i
      ok (s2, a)) ⦃ r => WritesIn st s r.1
        (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ⦄ := by
  have hPN := hP.n
  have hta := hP.e.tcb t ht
  have hst := (a_st hta).1
  obtain ⟨hRN1, -, hW1, -, -⟩ := clear_both hP s σ hRN hRE ht hk
  have hnt : specPtr n ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr n) = some (.notification z) := by
    rw [updK_kheap, Function.update_of_ne hnt, hkz]
  obtain ⟨xs, hw, -, hQ, -⟩ : ∃ xs : List U64, z.ntfnObj = .waitingNtfn (xs.map specPtr) ∧
      stOf (L.mem (L.wr s (tFaultA t) 0#u64)) n = 1#u64 ∧
      QueueRel (L.mem (L.wr s (tFaultA t) 0#u64)) T .Ep (qOf (L.mem (L.wr s (tFaultA t) 0#u64)) n) xs ∧
      ∀ y ∈ xs, BlockedOn (L.mem (L.wr s (tFaultA t) 0#u64)) n y := by
    have ho := (hRN1.at_ntfn hn hkz1).obj
    have hq' := hq
    rcases hzo : z.ntfnObj with _ | q | b <;> rw [hzo] at ho hq'
    · simp [Fl4SpecA64.Ntfn.ntfnQueue] at hq'
    · obtain ⟨h1, xs, -, rfl, h2, h3⟩ := ho
      exact ⟨xs, rfl, h1, h2, h3⟩
    · simp [Fl4SpecA64.Ntfn.ntfnQueue] at hq'
  have htx : t ∈ xs := by
    have hq' := hq
    rw [hw] at hq'
    simp only [Fl4SpecA64.Ntfn.ntfnQueue, List.mem_map] at hq'
    obtain ⟨y, hy, ey⟩ := hq'
    rw [← specPtr_inj ey]; exact hy
  step with obj.Tcb.block_obj.spec as ⟨i, hi⟩
  have hi' : i = n := hi.trans hb1
  subst hi'
  refine WP.spec_bind (Pₘ := fun s3 => WritesIn st s s3
    (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION))) ?_ ?_
  · unfold notification.cancel_signal
    refine WP.spec_bind (ntfn_dequeue_full hPN _ hn t xs hQ htx) ?_
    rintro s2 ⟨-, -, h3⟩
    have w2 : WritesIn st s s2 (fun b => EWrite T E R Bf b ∨ NWrite N T b) := hW1.trans h3.foot
    have hA2 : L.nodeAt s2 (L.cpu s2) layout.node.SCHED_ACTION = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := by
      rw [nodeAt_of_ksb w2.1, w2.2.1]
    refine WP.spec_mono (sts_footA s2 t sched.TS_INACTIVE hst (by rw [hA2]; exact hAct)) ?_
    intro s3 w3
    refine (w2.trans w3).mono fun b h => ?_
    rcases h with (h | h) | h | h
    · exact cw_e h
    · exact cw_n h
    · subst h; exact cw_n (Or.inr ⟨t, ht, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (h.trans hA2))
  · intro s3 w3
    rw [WP.spec_ok]
    exact w3

set_option maxHeartbeats 4000000 in
/-- **The write footprint of `cancel_ipc`** (every state but `BlockedOnReply`; module docstring). -/
theorem cancel_ipc_footA (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hnr : ∀ r, x.tcbState ≠ .blockedOnReply r)
    (hE : ∀ e', Fl4SpecA64.epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) :
    ipc.cancel_ipc st ar s a t ⦃ r => WritesIn st s r.1
      (CancelWA N T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ⦄ := by
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hx := hRE.at_tcb ht hk
  have hxN := hRN.at_tcb ht hk
  obtain ⟨-, hR1, hW1, -, hag⟩ := clear_both hP s σ hRN hRE ht hk
  have vf := val_fault hta
  have hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = L.mem s (tBlockA t) :=
    hag _ (a_blk hta).1 (by dsimp only; rw [val_blk hta, vf]; omega)
  unfold ipc.cancel_ipc faults.clear_fault
  step with obj.Tcb.set_fault_type.spec as ⟨s1, hs1⟩
  have e1 : s1 = L.wr s (tFaultA t) 0#u64 := by rw [hs1]; unfold fl4_abi.consts.fault.NullFault; rfl
  subst e1
  step with obj.Tcb.state.spec as ⟨w, hw⟩
  have hw' : w.val = tsCode x.tcbState := by
    rw [hw, hag _ (a_st hta).1 (by dsimp only; rw [val_st hta, vf]; omega)]; exact hx.st
  have hcS : ∀ e d, x.tcbState = .blockedOnSend e d → w = sched.TS_BLOCKED_ON_SEND := fun e d hs =>
    UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.2.1]; rfl)
  have hcR : ∀ e r d, x.tcbState = .blockedOnReceive e r d → w = sched.TS_BLOCKED_ON_RECV := fun e r d hs =>
    UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.1]; rfl)
  have hSR4 : sched.TS_BLOCKED_ON_RECV ≠ sched.TS_BLOCKED_ON_SEND := by rw [tsVals.2.2.1, tsVals.2.2.2.1]; decide
  have harm : ∀ (e' : Fl4SpecA64.ObjRef), Fl4SpecA64.epBlocked x.tcbState = some e' →
      ∃ e ∈ E, e' = specPtr e ∧ L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e ∧
        ∃ z, σ.kheap (specPtr e) = some (.endpoint z) ∧ specPtr t ∈ z.epQueue := fun e' hb => by
    obtain ⟨heE, z, hkz, hq⟩ := hE e' hb
    have he' : specPtr (L.mem s (tBlockA t)) = e' := hx.blk e' hb
    subst he'
    exact ⟨_, heE, rfl, hb1, z, hkz, hq⟩
  by_cases hSd : ∃ e' d, x.tcbState = .blockedOnSend e' d
  · obtain ⟨e', d, hs⟩ := hSd
    obtain ⟨e, he, rfl, hbe, z, hkz, hq⟩ := harm e' (by rw [hs]; rfl)
    have hwS := hcS _ d hs
    rw [if_pos hwS]
    exact ep_arm_footA hP s a σ ht hk he hkz hq hR1 hW1 hbe
      (Or.inl ⟨d, hs, by rw [hwS]; exact hSR4.symm⟩) hAct
  by_cases hRc : ∃ e' ro d, x.tcbState = .blockedOnReceive e' ro d
  · obtain ⟨e', ro, d, hs⟩ := hRc
    obtain ⟨e, he, rfl, hbe, z, hkz, hq⟩ := harm e' (by rw [hs]; rfl)
    have hwR := hcR _ ro d hs
    rw [if_neg (by rw [hwR]; exact hSR4), if_pos hwR]
    exact ep_arm_footA hP s a σ ht hk he hkz hq hR1 hW1 hbe (Or.inr ⟨ro, d, hs, hwR⟩) hAct
  have hwS : w ≠ sched.TS_BLOCKED_ON_SEND := fun h =>
    hSd (tsCode_four (by rw [← hw', h, tsVals.2.2.2.1]; rfl))
  have hwR : w ≠ sched.TS_BLOCKED_ON_RECV := fun h =>
    hRc (tsCode_three (by rw [← hw', h, tsVals.2.2.1]; rfl))
  rw [if_neg hwS, if_neg hwR]
  by_cases hNc : ∃ n', x.tcbState = .blockedOnNotification n'
  · obtain ⟨n', hs⟩ := hNc
    obtain ⟨hnN, z, hkz, hq⟩ := hN n' hs
    have hn' : specPtr (L.mem s (tBlockA t)) = n' := hxN.blk n' hs
    subst hn'
    have hw6 : w = sched.TS_BLOCKED_ON_NTFN := UScalar.eq_of_val_eq (by rw [hw', hs, tsVals.2.2.2.2]; rfl)
    rw [if_pos hw6]
    exact ntfn_arm_footA hP s a σ hRN hRE ht hk hnN hkz hq hb1 hAct
  have hw6 : w ≠ sched.TS_BLOCKED_ON_NTFN := fun h =>
    hNc (tsCode_six' (by rw [← hw', h, tsVals.2.2.2.2]; rfl))
  have hw5 : w ≠ sched.TS_BLOCKED_ON_REPLY := fun h => by
    obtain ⟨r, hr⟩ := tsCode_five (by rw [← hw', h]; unfold sched.TS_BLOCKED_ON_REPLY; rfl)
    exact hnr r hr
  rw [if_neg hw6, if_neg hw5, WP.spec_ok]
  exact hW1.mono fun b h => cw_e h

end
end
end Fl4ProofsA64.P3.Endp
