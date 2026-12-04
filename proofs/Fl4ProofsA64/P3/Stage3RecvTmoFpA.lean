/-
P3 (aarch64, A64-P3 Stage 3, Lift 2c): **`receive_from_sender` from a waiting sender with a timeout fault and an SC**,
without a reply push (`rv = 0`, or no grant and no grant-reply): the transfer is `do_fault_transfer`'s timeout arm (`EpFaultTmoA`), which also writes
the sender's SC (`update_consumed`); the sender then becomes `Inactive`.

`EpFaultXferA.FaultOKA` excludes this fault, so `receive_from_senderA` / `receive_from_sender_fpA` do not cover it.
The SC words are in the scheduler write footprint `Wr` (`hscW`), so both of their conclusions hold here too.

* **`receive_from_sender_tmoScA`**: one spec outcome (`specRecvSendA`), `EpStateRel`, `SR`, `FpA` and the narrow
  write set `RecvSFpA`.

Case selectors / placement: the sender's timeout fault `hf`, its SC (`hsc`, `hsc0`, the SC object `hky`), `hni` (not an
idle thread), `rv = 0` or the sender cannot grant. No named premise beyond `hTO` (discharged by `ipcSchedOpsA`). New module.
-/
import Fl4ProofsA64.P3.Stage3RecvSendFpA
import Fl4ProofsA64.P3.EpFaultTmoA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop} {NotIdle : U64 → Prop}

open Fl4SpecA64 in
set_option maxHeartbeats 1000000 in
/-- **`receive_from_sender` from a sender with a timeout fault and an SC, without a reply push** (module docstring). -/
theorem receive_from_sender_tmoScA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hTO : TimeoutScOpA st ar T E R Bf SR NotIdle)
    (hP : EPlaced T E R Bf) {th : TypedHeapA} {kb : U64} (hPl : PlaceA th kb)
    (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (hSt : StateRelA th (L.mem s) σ) (hC : BufCover st T Bf s σ)
    (hNative : BufNativeA T (L.mem s))
    (hoff : ∀ y, IsSlotA th y → ¬ EWrite T E R Bf y ∧ ¬ EWrite T E R Bf (core.num.U64.wrapping_add y 8#u64))
    {t : U64} (ht : t ∈ T) (hth : th t = some .tcb) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hnb : tsCode xt.tcbState ≠ 4)
    {e sd : U64} (he : e ∈ E) {q : List ObjRef}
    (hk : σ.kheap (specPtr e) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hsh : th sd = some .tcb) {xs : Tcb} (hks : σ.kheap (specPtr sd) = some (.tcb xs))
    {bd : Word} (hf : xs.tcbFault = some (.timeout bd)) (rv : U64)
    (hnp : ∀ e' dd, xs.tcbState = .blockedOnSend e' dd →
      rv = 0#u64 ∨ (dd.senderCanGrant = false ∧ dd.senderCanGrantReply = false))
    (hni : NotIdle sd) (hsc0 : L.mem s (scA sd) ≠ 0#u64)
    (hsc : xs.tcbSchedContext = some (specPtr (L.mem s (scA sd))))
    {y : SchedContext} {n : Nat} (hky : σ.kheap (specPtr (L.mem s (scA sd))) = some (.schedContext y n))
    (hscW : ∀ b : U64, (L.mem s (scA sd)).val ≤ b.val ∧
      b.val < (L.mem s (scA sd)).val + 2 ^ (n + minSchedContextBits) → Wr σ s b) :
    endpoint.receive_from_sender st ar s a t e rv ⦃ r => r.2 = a ∧
      ¬ (specRecvSendA (specPtr t) (specPtr e) (optRef rv) (specPtr sd :: q) σ).2 ∧
      (∃ σ', ((), σ') ∈ (specRecvSendA (specPtr t) (specPtr e) (optRef rv) (specPtr sd :: q) σ).1 ∧
        EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1) ∧
      WritesIn st s r.1 (RecvSFpA st T Bf Wr σ s t e sd) ⦄ := by
  obtain ⟨hst1, xs0, hxs0, hq, hQ, hB⟩ := hR.at_ep he hk
  obtain ⟨sd', xs', rfl⟩ := List.exists_cons_of_ne_nil hxs0
  simp only [List.map_cons, List.cons.injEq] at hq
  obtain ⟨hd', hq'⟩ := hq
  have hdd : sd = sd' := specPtr_inj hd'
  subst hdd
  have hsT : sd ∈ T := hQ.mem sd (by simp)
  have hsa := hP.tcb sd hsT
  have hxs := hR.at_tcb hsT hks
  have hxt := hR.at_tcb ht hkt
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd (by simp)).1
  have hsb : L.mem s (tBlockA sd) = e := (hB sd (by simp)).2
  obtain ⟨e', dd, hstd⟩ := tsCode_four (hxs.st.symm.trans hs4)
  have he' : e' = specPtr e := by
    have := hxs.blk e' (by rw [hstd]; rfl); rw [hsb] at this; exact this.symm
  subst he'
  obtain ⟨hbadge, hflags⟩ := hxs.send _ _ hstd
  have hts : t ≠ sd := by intro h; subst h; exact hnb (hxt.st.symm.trans hs4)
  have hse : specPtr sd ≠ specPtr e := kheap_ne hks hk (fun _ h1 h2 => by subst h1; cases h2)
  have hte : specPtr t ≠ specPtr e := kheap_ne hkt hk (fun _ h1 h2 => by subst h1; cases h2)
  have hts' : specPtr t ≠ specPtr sd := fun h => hts (specPtr_inj h)
  have hsw : specPtr sd ≠ specPtr (L.mem s (scA sd)) := fun h => by rw [h, hky] at hks; cases hks
  have htw : specPtr t ≠ specPtr (L.mem s (scA sd)) := fun h => by rw [h, hky] at hkt; cases hkt
  have hwe : specPtr (L.mem s (scA sd)) ≠ specPtr e := fun h => by rw [h, hk] at hky; cases hky
  unfold endpoint.receive_from_sender
  step with endpoint.get_queue.spec as ⟨q0, hq0⟩
  have hhead : q0.head = sd := by rw [hq0, epQ_eq]; exact hQ.head
  rw [hhead]
  have hd : specPtr sd ∈ (Endpoint.sendEP (specPtr sd :: q)).epQueue := by simp [Endpoint.epQueue]
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw hP s σ hR he hk hd)
    (ep_dequeue_full hP s he sd (sd :: xs') hQ (by simp))) ?_
  rintro s1 ⟨⟨-, hR1, hW1, hE1, hA1⟩, -, -, hQA, -⟩
  have hS1 := hO.stable _ _ _ _ hSR hW1 hE1 (NoBlockE.updO _ _ fun _ h => by cases h)
  set σ1 := updK σ (specPtr e) (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) with hσ1
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb xt) := by rw [hσ1, updK_kheap, Function.update_of_ne hte, hkt]
  have hks1 : σ1.kheap (specPtr sd) = some (.tcb xs) := by rw [hσ1, updK_kheap, Function.update_of_ne hse, hks]
  have hky1 : σ1.kheap (specPtr (L.mem s (scA sd))) = some (.schedContext y n) := by
    rw [hσ1, updK_kheap, Function.update_of_ne hwe, hky]
  have hsc1 : L.mem s1 (scA sd) = L.mem s (scA sd) :=
    hW1.2.2 _ (field_aligned (hP.tcb sd hsT) (by simp) (by simp))
      (not_ew_offA hP hsT (K := 3464#u64) (by simp) (by unfold TWOffN; simp) (by simp) (by simp))
  have hbw : L.mem s1 (tBadgeA sd) = L.mem s (tBadgeA sd) := hA1 _ (a_badge hsa).1 ⟨sd, hsT, (a_badge hsa).2⟩
  have hfw : L.mem s1 (tFlagsA sd) = L.mem s (tFlagsA sd) := hA1 _ (a_flags hsa).1 ⟨sd, hsT, (a_flags hsa).2⟩
  step with obj.Tcb.block_badge.spec as ⟨bdg, hbdg⟩
  step with obj.Tcb.block_flags.spec as ⟨fl, hfl⟩
  simp only [lift, bind_ok]
  have hg : (fl &&& endpoint.FLAG_GRANT != 0#u64) = dd.senderCanGrant := by
    rw [hfl, hfw, hflags]; exact flags_grantA dd
  have hgr : (fl &&& endpoint.FLAG_GRANT_REPLY != 0#u64) = dd.senderCanGrantReply := by
    rw [hfl, hfw, hflags]; exact flags_grantReplyA dd
  have hc : (fl &&& endpoint.FLAG_CALL != 0#u64) = dd.senderIsCall := by
    rw [hfl, hfw, hflags]; exact flags_callA dd
  have hbb : bdg.bv = dd.senderBadge := by rw [hbdg, hbw]; exact hbadge
  rw [hg, hgr, hc]
  have hmem : ∀ z, IsSlotA th z → L.mem s1 z = L.mem s z ∧
      L.mem s1 (core.num.U64.wrapping_add z 8#u64) = L.mem s (core.num.U64.wrapping_add z 8#u64) := by
    intro z hz
    have hal : Aligned z := by have := (IsSlotA.al32 hPl hz).1; unfold Aligned; omega
    exact ⟨hW1.2.2 z hal (hoff z hz).1, hW1.2.2 _ (wa_al hal (by simp)) (hoff z hz).2⟩
  have hSt1 := hSt.updEpA hPl hmem hk (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))
  have hC1 : BufCover st T Bf s1 σ1 :=
    BufCover.ewA hP hC hW1 fun u _ x hx => by
      have hne : specPtr u ≠ specPtr e := fun h => by
        rw [h, hσ1, updK_kheap, Function.update_self] at hx; cases hx
      rwa [hσ1, updK_kheap, Function.update_of_ne hne] at hx
  -- the transfer, with `update_consumed`
  have htr : ipc.do_ipc_transfer st ar s1 a sd e bdg dd.senderCanGrant t ⦃ s2 => ∃ σ2,
      doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) bdg.bv dd.senderCanGrant (specPtr t) σ1 =
        ({((), σ2)}, False) ∧
      EpStateRel T E R Bf (L.mem s2) σ2 ∧ SR s2 σ2 ∧
      (∃ s0, WritesIn st s0 s2 (EWrite T E R Bf) ∧
        WritesIn st s1 s0 (fun b => (L.mem s1 (scA sd)).val ≤ b.val ∧
          b.val < (L.mem s1 (scA sd)).val + 2 ^ (n + minSchedContextBits)) ∧
        Agree (L.mem s0) (L.mem s2) (fun b => ¬ RcvRegA t b ∧ ¬ BufW Bf b)) ∧
      (∃ y', σ2.kheap (specPtr (L.mem s1 (scA sd))) = some (.schedContext y' n)) ∧
      (∀ p, p ≠ specPtr t → p ≠ specPtr (L.mem s1 (scA sd)) → σ2.kheap p = σ1.kheap p) ∧
      ∃ x', σ2.kheap (specPtr t) = some (.tcb x') ⦄ := by
    have hspec : doIpcTransfer (Z := Unit) (specPtr sd) (some (specPtr e)) bdg.bv dd.senderCanGrant (specPtr t) σ1 =
        doFaultTransfer (Z := Unit) bdg.bv (specPtr sd) (specPtr t) (ipcBufOfA true xt) σ1 := by
      unfold doIpcTransfer
      rw [nd_bind_one (lookupIpcBuffer_eqA hkt1 true), nd_bind_one (threadGet_eq _ hks1), hf]
    unfold ipc.do_ipc_transfer
    refine WP.spec_bind (lookup_buf_full s1 σ1 hSt1 hth ht hkt1 hC1 (hNative.ewA hP hW1) true) ?_
    rintro rbw ⟨hrw0, hrwB⟩
    step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
    have hft0 : ¬ ft = fl4_abi.consts.fault.NullFault := by
      intro h
      have : L.mem s1 (tFaultA sd) = 0#u64 := by rw [← hft, h]; unfold fl4_abi.consts.fault.NullFault; rfl
      rw [(hR1.at_tcb hsT hks1).fault0.1 this] at hf; cases hf
    rw [if_neg hft0]
    refine WP.spec_mono (do_fault_transfer_timeoutScA hTO hO.to0 hP s1 a σ1 hR1 hS1 hsT ht (Ne.symm hts) hks1 hkt1 hf
      (by rw [hsc1]; exact hsc) hni (by rw [hsc1]; exact hsc0) (by rw [hsc1]; exact hky1)
      (buf_caseA hrw0 hrwB) bdg) ?_
    rintro s2 ⟨σ2, h1, b1, b2, ⟨s0, -, c2, c3, c4⟩, -, b5, b6, x', b7, -⟩
    exact ⟨σ2, hspec.trans h1, b1, b2, ⟨s0, c2, c3, c4⟩, b5, b6, x', b7⟩
  refine WP.spec_bind htr ?_
  rintro s2 ⟨σ2, hT, hR2, hS2, ⟨s0, hW2, hWsc, hAg⟩, ⟨y', hky2⟩, hfr2, x2, hkt2⟩
  rw [hsc1] at hky2 hfr2 hWsc
  rw [hbb] at hT
  -- the writes up to here
  have hfp : WritesIn st s s2 (RecvSFpA st T Bf Wr σ s t e sd) := by
    refine ⟨hW2.1.trans (hWsc.1.trans hW1.1), hW2.2.1.trans (hWsc.2.1.trans hW1.2.1), fun b hb hn => ?_⟩
    have a1 : L.mem s2 b = L.mem s0 b := hAg b hb
      ⟨fun h => hn (Or.inl (Or.inr (Or.inr (Or.inl h)))), fun h => hn (Or.inl (Or.inr (Or.inr (Or.inr h))))⟩
    have a2 : L.mem s0 b = L.mem s1 b := hWsc.2.2 b hb fun h => hn (Or.inr (Or.inr (hscW b h)))
    have a3 : L.mem s1 b = L.mem s b := hQA b hb ⟨fun h => hn (Or.inl (Or.inl h)),
      fun ⟨w, hw, hl⟩ => hn (Or.inl (Or.inr (Or.inl ⟨w, hQ.mem w hw, (hB w hw).2, hl⟩)))⟩
    exact a1.trans (a2.trans a3)
  have hz1 : SSzA σ σ1 := ssz_of_epStep hE1
  have hz2 : SSzA σ σ2 := by
    refine hz1.trans fun p z k hz => ?_
    by_cases hpw : p = specPtr (L.mem s (scA sd))
    · rw [hpw, hky2] at hz
      cases hz
      exact ⟨y, by rw [hpw]; exact hky1⟩
    by_cases hpt : p = specPtr t
    · rw [hpt, hkt2] at hz; cases hz
    exact ⟨z, by rw [← hfr2 p hpt hpw]; exact hz⟩
  have hpre2 : FpA st T E R Bf Wr σ s s2 :=
    ((hW1.mono fun _ h => Or.inl h).trans1 (hWsc.mono fun b h => Or.inr (hscW b h))).trans1
      (hW2.mono fun _ h => Or.inl h)
  have hks2 : σ2.kheap (specPtr sd) = some (.tcb xs) := by rw [hfr2 _ (Ne.symm hts') hsw, hks1]
  have hk1e : σ1.kheap (specPtr e) = some (.endpoint (epDeq (.sendEP (specPtr sd :: q)) (specPtr sd))) := by
    rw [hσ1, updK_kheap, Function.update_self]
  have hsb1 : L.mem s1 (tBlockA sd) = e := by rw [hA1 _ (a_blk hsa).1 ⟨sd, hsT, (a_blk hsa).2⟩, hsb]
  have hq1 := dequeued_not_queued hR1 he hsb1 hk1e
    (epDeq_not_mem (z := .sendEP (specPtr sd :: q)) (xs := sd :: xs') (by rw [hq']; rfl) hQ.nodup sd)
  have hq2 : ∀ e'' ∈ E, ∀ z, σ2.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    have hne : specPtr e'' ≠ specPtr t := by intro h; rw [h, hkt2] at hz; cases hz
    have hnw : specPtr e'' ≠ specPtr (L.mem s (scA sd)) := by intro h; rw [h, hky2] at hz; cases hz
    exact hq1 e'' he'' z (by rwa [hfr2 _ hne hnw] at hz)
  -- the sporadic unblock and `Inactive`
  have hnr : runnable xs.tcbState = false := by rw [hstd]; rfl
  have hnq2 := hO.notQueued _ _ sd xs hS2 hks2 hnr
  refine WP.spec_bind (WP.spec_and (hO.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)
    (hF.unblockSporadic s2 σ2 sd xs hR2 hS2 hsT hks2 hnr hnq2)) ?_
  rintro s3 ⟨⟨σ3, hA, hf3, hv3, hS3⟩, hw3⟩
  have hz3 : SSzA σ σ3 := hz2.trans (hF.unblockSz _ _ _ hA)
  have h3 : WritesIn st s s3 (RecvSFpA st T Bf Wr σ s t e sd) :=
    WritesIn.schedA hF hfp hz2 (B := fun _ => False) (hw3.mono fun _ h => Or.inr h)
      (fun _ h => h.elim) (fun _ h => Or.inr (Or.inr h))
  have hpre3 : FpA st T E R Bf Wr σ s s3 := FpA.trans hF hpre2 hz2 (FpA.of_wr hw3)
  have hR3 := hR2.frame hP hf3 hv3
  obtain ⟨xs3, hks3, hs3st, -, -, hs3f, -⟩ := hv3.2.2.1 _ _ hks2
  have hq3 : ∀ e'' ∈ E, ∀ z, σ3.kheap (specPtr e'') = some (.endpoint z) → specPtr sd ∉ z.epQueue := by
    intro e'' he'' z hz
    obtain ⟨z2, hz2', -⟩ := hR2.ep e'' he''
    rw [hv3.1 _ _ hz2'] at hz
    injection hz with hz; injection hz with hz; subst hz
    exact hq2 e'' he'' z2 hz2'
  have hxs3 := hR3.at_tcb hsT hks3
  have hst3 : xs3.tcbState = .blockedOnSend (specPtr e) dd := hs3st.trans hstd
  step with obj.Tcb.fault_type.spec as ⟨ft, hft⟩
  have hf3' : xs3.tcbFault ≠ none := by rw [hs3f, hf]; exact fun h => by cases h
  have hne : (ft != fl4_abi.consts.fault.NullFault) = true := by
    rw [bne_iff_ne, hft]
    intro c
    exact hf3' (hxs3.fault0.1 (c.trans (by unfold fl4_abi.consts.fault.NullFault; rfl)))
  have hred : ∀ {α : Type} (x z : α), (if dd.senderIsCall = true then x
      else if (ft != fl4_abi.consts.fault.NullFault) = true then x else z) = x := by
    intro α x z
    by_cases c : dd.senderIsCall = true
    · rw [if_pos c]
    · rw [if_neg c, if_pos hne]
  rcases hnp _ _ hstd with hrv0 | ⟨hng, hngr⟩ <;>
    [simp only [hred, show (rv != 0#u64) = false by rw [hrv0]; simp, Bool.false_eq_true, ↓reduceIte, ite_self];
     simp only [hred, hng, hngr, Bool.false_eq_true, ↓reduceIte, ite_self]]
  all_goals
    have hNBI := NoBlockE.updT hks3 { xs3 with tcbState := .inactive }
      (Or.inr (Or.inr ⟨rfl, (by rw [hst3]; rfl), (by rw [hst3]; exact fun h => by cases h)⟩))
    have hI := set_thread_state_relF hO hF hP s3 σ3 hR3 hS3 hsT hks3 hq3 .inactive (by decide) sched.TS_INACTIVE
      (by unfold sched.TS_INACTIVE; rfl) hNBI
    refine WP.spec_bind (WP.spec_and hI (set_thread_state_fpA hO.to0 hF.to0 hP hS3 s3 σ3 hR3 (WritesIn.refl _ _)
      (EpStep.refl _) hsT hks3 hq3 .inactive (by decide) sched.TS_INACTIVE (by unfold sched.TS_INACTIVE; rfl) hNBI)) ?_
    rintro s4 ⟨⟨h4a, h4b, h4c⟩, hw4⟩
    rw [WP.spec_ok]
    have hrun := recvSend_inactA (optRef rv) hk hks hse hstd hT hks2 hA hks3 (Or.inr hf3')
      (Or.imp id (fun h => by rw [h]; exact optRef_zero) (hnp _ _ hstd).symm)
    refine ⟨rfl, by rw [hrun]; exact not_false, ⟨_, by rw [hrun]; exact Set.mem_singleton _, h4a, h4b,
      FpA.trans hF hpre3 hz3 h4c⟩, ?_⟩
    exact WritesIn.schedA hF h3 hz3 hw4 (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))

end

end

end Fl4ProofsA64.P3.Endp
