/-
P3 (aarch64, A64-P3 Stage 3, Lift 2): **the footprint-and-keep sibling of `cancel_badged_sends`' loop** (`P3/EpCancelA`'s
`badged_deq` / `badged_loop` / `cancel_badged_rel`, whose statements are unchanged), as `P3/DelEpLoopA` for
`cancel_all_ipc`. `cancel_badged_relF` adds `LKeepA` (spec keep, SC sizes, the write set, `LoopInvA`), `BlkMonoA` on the
endpoint, and "each thread queued before is unqueued or still queued".

No named premise (the interfaces are `SchedOpsEA` / `SchedFootEA`); new module.
-/
import Fl4ProofsA64.P3.DelEpLoopA
import Fl4ProofsA64.P3.DelBlkKeepA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

/-- The thread at `r` is unqueued, or still in the queue of `y`. -/
def BQueuedA (σ : Fl4SpecA64.State Unit) (y : Fl4SpecA64.Endpoint) (r : Fl4SpecA64.ObjRef) : Prop :=
  NoBA σ r ∨ r ∈ y.epQueue

variable (st T E R Bf SR Wr) in
/-- `BInv` with the keep from the loop's entry, the whole queue inside `Q`, and the blocking facts. -/
def BInvF (Q : Set U64) (e b : U64) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    (x : S × U64 × U64) : Prop :=
  ∃ σ' y, ∃ kept rest : List U64, EpStateRel T E R Bf (L.mem x.1) σ' ∧ SR x.1 σ' ∧
    σ'.kheap (specPtr e) = some (.endpoint y) ∧
    y.epQueue = (kept ++ rest).map specPtr ∧ (∀ q, y ≠ .recvEP q) ∧ x.2.1 = rest.headD 0#u64 ∧
    rest.length ≤ x.2.2.val ∧ (∀ t ∈ rest, t ∈ T → L.mem x.1 (affA t) = L.cpu x.1) ∧
    (∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) (rest.map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1) ∧
    ((Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 → (Fl4Spec.NonDet.mapMx (rrb e b) (rest.map specPtr) σ').2) ∧
    LKeepA st R Wr Q e σ0 s0 σ' x.1 ∧ (∀ t ∈ kept ++ rest, t ∈ Q) ∧ BlkMonoA (specPtr e) σ0 σ' ∧
    (∀ r ∈ q0, BQueuedA σ' y r) ∧ y.epQueue.Sublist q0

/-- **One dequeue-and-restart step of the loop**, with the footprint and keep. -/
theorem badged_deqF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e b : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    {s : S} {σ' : Fl4SpecA64.State Unit} {y : Fl4SpecA64.Endpoint} {kept rest' : List U64} {t0 nx fuel1 : U64}
    (hR : EpStateRel T E R Bf (L.mem s) σ') (hSR : SR s σ') (hky : σ'.kheap (specPtr e) = some (.endpoint y))
    (hq : y.epQueue = (kept ++ t0 :: rest').map specPtr) (hnr : ∀ q, y ≠ .recvEP q)
    (hQ : QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) (kept ++ t0 :: rest')) (ht0T : t0 ∈ T) {xt : Fl4SpecA64.Tcb}
    (hkt : σ'.kheap (specPtr t0) = some (.tcb xt)) {d : Fl4SpecA64.SenderPayload}
    (hst : xt.tcbState = .blockedOnSend (specPtr e) d) (hbe : L.mem s (tBlockA t0) = e) (hb : d.senderBadge = b.bv)
    (hnx : nx = rest'.headD 0#u64) (hlen : rest'.length ≤ fuel1.val)
    (hon : ∀ t ∈ t0 :: rest', t ∈ T → L.mem s (affA t) = L.cpu s)
    (hinc : ∀ z, z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) ((t0 :: rest').map specPtr) σ').1 →
      z ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1)
    (hfail : (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 →
      (Fl4Spec.NonDet.mapMx (rrb e b) ((t0 :: rest').map specPtr) σ').2)
    (K : LKeepA st R Wr Q e σ0 s0 σ' s) (hqs : ∀ t ∈ kept ++ t0 :: rest', t ∈ Q)
    (M : BlkMonoA (specPtr e) σ0 σ') (hbq : ∀ r ∈ q0, BQueuedA σ' y r) (hsub : y.epQueue.Sublist q0) :
    (do
      let s1 ← endpoint.ep_dequeue st s e t0
      let s2 ← endpoint.restart_thread_if_no_fault st s1 t0
      ok (ControlFlow.cont (s2, nx, fuel1) : ControlFlow (S × U64 × U64) S)) ⦃ r =>
      ∃ x' : S × U64 × U64, r = (ControlFlow.cont x' : ControlFlow (S × U64 × U64) S) ∧
        BInvF st T E R Bf SR Wr Q e b σ0 s0 q0 x' ∧ x'.2.2 = fuel1 ⦄ := by
  have hd : specPtr t0 ∈ y.epQueue := by rw [hq]; simp
  have ht0Q : t0 ∈ Q := hqs t0 (by simp)
  refine WP.spec_bind (WP.spec_and (ep_dequeue_rel hO hP s σ' hR hSR he hky hd)
    (ep_dequeue_sigE hP s he t0 (kept ++ t0 :: rest') hQ (by simp) (Q := Q) hqs)) ?_
  rintro s1 ⟨⟨hdq, hR1, hS1, hA1⟩, hw1⟩
  have hte : specPtr t0 ≠ specPtr e := by intro h; rw [h, hky] at hkt; cases hkt
  have hktd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr t0) = some (.tcb xt) := by
    rw [updK_kheap, Function.update_of_ne hte, hkt]
  have hkyd : (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))).kheap (specPtr e) =
      some (.endpoint (epDeq y (specPtr t0))) := by rw [updK_kheap, Function.update_self]
  have hta := hP.tcb t0 ht0T
  have hb1 : L.mem s1 (tBlockA t0) = e := (hA1 _ (a_blk hta).1 ⟨t0, ht0T, (a_blk hta).2⟩).trans hbe
  obtain ⟨hrq, hnq, hdnr⟩ := epDeq_send_rm hnr hq hQ.nodup
  have hq1 := dequeued_not_queued hR1 he hb1 hkyd hnq
  have K1 : LKeepA st R Wr Q e σ0 s0 (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) s1 :=
    ⟨K.keep.trans (EpSpecKeepA.of_upd hky ⟨_, rfl⟩), K.sz.trans (ssz_of_epStep (EpStep.ep hky)),
      FpEA.trans hF.to0 K.fp K.sz (FpEA.of_sw hw1), fun m n h => (K.inv m n h).updEp hky⟩
  have hc : tsCode xt.tcbState = 3 ∨ tsCode xt.tcbState = 4 := Or.inr (by rw [hst]; rfl)
  have hnn : (∀ n, xt.tcbState ≠ .blockedOnNotification n) ∧ ∀ r, xt.tcbState ≠ .blockedOnReply r :=
    ⟨(fun n h => by rw [hst] at h; cases h), (fun r h => by rw [hst] at h; cases h)⟩
  refine WP.spec_bind (restart_sigE hO hF hP s1 _ hR1 hS1 ht0T hktd hq1
    (RestartOK.of_blk ⟨Or.inr (Or.inr (Or.inl ⟨_, _, hst⟩)), by rw [hst]; rfl⟩)
    ((hO.coreKeep _ _ _ _ hSR hS1).onCore ht0T (hon t0 List.mem_cons_self ht0T)) hnn (Q := Q) (e := e) ht0Q) ?_
  rintro s2 ⟨hnf, σ'', hres, hR2, hS2, hkeep, -, hK, hZ, hW, hI⟩
  rw [WP.spec_ok]
  have heq : rrb e b (specPtr t0) σ' = _ := rrb_deq_eq hkt hst hb hdq
  have Md : BlkMonoA (specPtr e) σ' (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) :=
    tcbEpDequeue_blkA (specPtr t0) (specPtr e) σ' ((), _) (by rw [hdq]; exact rfl)
  have Mr : BlkMonoA (specPtr e) (updK σ' (specPtr e) (.endpoint (epDeq y (specPtr t0)))) σ'' :=
    restartThreadIfNoFault_blkA (specPtr e) (specPtr t0) _ ((), σ'') hres
  have n0 : NoBA σ'' (specPtr t0) := restartThreadIfNoFault_noBA (r := ((), σ'')) hres
  have K2 : LKeepA st R Wr Q e σ0 s0 σ'' s2 :=
    ⟨K1.keep.trans hK, K1.sz.trans hZ, FpEA.trans hF.to0 K1.fp K1.sz hW,
      fun m n h => hI m n (K1.inv m n h) ((K1.inv m n h).offCur hktd hc)⟩
  have hbq' : ∀ r ∈ q0, BQueuedA σ'' (epDeq y (specPtr t0)) r := fun r hr => by
    rcases hbq r hr with h | h
    · exact Or.inl ((h.mono Md).mono Mr)
    · by_cases c : r = specPtr t0
      · exact Or.inl (c ▸ n0)
      · refine Or.inr ?_
        rw [epDeq_queue]
        unfold Fl4SpecA64.removeAll
        exact List.mem_filter.2 ⟨h, decide_eq_true (Ne.symm c)⟩
  refine ⟨_, rfl, ⟨σ'', epDeq y (specPtr t0), kept, rest', hR2, hS2, hkeep _ _ hkyd, hrq, hdnr, hnx, hlen,
    fun t ht hT => (hO.coreKeep _ _ _ _ hSR hS2).onCore hT (hon t (List.mem_cons_of_mem _ ht) hT),
    fun z hz => hinc z (mapMx_cons_mem (g := rrb e b) (l := rest'.map specPtr) (rrb_deq_mem hkt hst hb hdq hres) z hz),
    fun hw => mapMx_cons_fail (l := rest'.map specPtr) (by rw [heq]; exact hnf) (by rw [heq]; exact hres)
      (hfail hw), K2, fun t ht => hqs t ?_, M.trans (Md.trans Mr), hbq', by rw [epDeq_queue]; unfold Fl4SpecA64.removeAll; exact List.filter_sublist.trans hsub⟩, rfl⟩
  rcases List.mem_append.1 ht with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

set_option maxHeartbeats 4000000 in
/-- **The loop of `cancel_badged_sends`** on `EpStateRel ∧ SR`, with the footprint and keep. -/
theorem badged_loopF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr) (hP : EPlaced T E R Bf)
    {Q : Set U64} {e b : U64} (he : e ∈ E) (σ0 : Fl4SpecA64.State Unit) (s0 : S) (q0 : List Fl4SpecA64.ObjRef)
    (x0 : S × U64 × U64) (h0 : BInvF st T E R Bf SR Wr Q e b σ0 s0 q0 x0) :
    endpoint.cancel_badged_sends_loop st x0.1 e b x0.2.1 x0.2.2 ⦃ s' => ¬ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).2 ∧
      ∃ σf, ((), σf) ∈ (Fl4Spec.NonDet.mapMx (rrb e b) q0 σ0).1 ∧ EpStateRel T E R Bf (L.mem s') σf ∧ SR s' σf ∧
      LKeepA st R Wr Q e σ0 s0 σf s' ∧ BlkMonoA (specPtr e) σ0 σf ∧
      ∃ y, σf.kheap (specPtr e) = some (.endpoint y) ∧ (∀ r ∈ q0, BQueuedA σf y r) ∧ y.epQueue.Sublist q0 ⦄ := by
  unfold endpoint.cancel_badged_sends_loop
  apply loop.spec_decr_nat (measure := fun x : S × U64 × U64 => x.2.2.val)
    (inv := BInvF st T E R Bf SR Wr Q e b σ0 s0 q0) _ _ x0 ?_ h0
  rintro ⟨s, t, fuel⟩ ⟨σ', y, kept, rest, hR, hSR, hky, hq, hnr, ht, hlen, hon, hinc, hfail, K, hqs, M, hbq, hsub⟩
  simp only at hR hSR hky hq hnr ht hlen hon hinc hfail K hqs M hbq hsub ⊢
  have hEP := hR.at_ep he hky
  obtain ⟨xs, hQ, hxs, hB⟩ := hEP.queue
  have hxs' : xs = kept ++ rest := by
    rw [hq] at hxs
    exact (List.map_injective_iff.2 (fun a b h => specPtr_inj h) hxs).symm
  subst hxs'
  unfold endpoint.cancel_badged_sends_loop.body
  step with obj.Tcb.is_null.spec as ⟨bn, hbn⟩
  cases rest with
  | nil =>
    simp only [List.headD_nil] at ht
    subst ht
    simp only [hbn, decide_true, ↓reduceIte, WP.spec_ok]
    exact ⟨fun h => hfail h, σ', hinc _ rfl, hR, hSR, K, M, y, hky, hbq, hsub⟩
  | cons t0 rest' =>
    simp only [List.headD_cons] at ht
    subst t
    have ht0T : t0 ∈ T := hQ.mem t0 (by simp)
    have ht00 : t0 ≠ 0#u64 := hQ.ne0 hP.tcb t0 (by simp)
    simp only [hbn, ht00, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hf0 : fuel > 0#u64 := by
      simp only [List.length_cons] at hlen
      show (0#u64 : U64).val < fuel.val; simp; omega
    simp only [hf0, ↓reduceIte]
    step as ⟨fuel1, hfuel1⟩
    have hseg := hQ.seg
    rw [Seg_mid] at hseg
    obtain ⟨-, -, hnext, -⟩ := hseg
    unfold tcbqueue.next_of
    step with tcbqueue.next.spec as ⟨nx, hnx⟩
    try simp only [bind_ok]
    obtain ⟨hbe, hcode⟩ := hB t0 (by simp)
    obtain ⟨xt, hkt, hTRE⟩ := hR.tcb t0 ht0T
    have h4 : (L.mem s (stA t0)).val = 4 := by
      cases y with
      | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at hq
      | recvEP q => exact absurd rfl (hnr q)
      | sendEP q =>
        obtain ⟨-, ys, -, hys, hQ', hqo⟩ := hEP
        have := hQ'.unique hP.tcb hQ
        rw [this] at hqo
        exact (hqo t0 (by simp)).1
    obtain ⟨e', d, hst⟩ : ∃ e' d, xt.tcbState = .blockedOnSend e' d := by
      have := hTRE.st; rw [h4] at this
      exact tsCode_four this.symm
    have he' : e' = specPtr e := by
      rw [← hTRE.blk e' (by simp [hst, Fl4SpecA64.epBlocked]), hbe]
    subst he'
    have hbdg : (L.mem s (tBadgeA t0)).bv = d.senderBadge := (hTRE.send _ d hst).1
    step with obj.Tcb.block_badge.spec as ⟨i, hi⟩
    subst hi
    by_cases hm : L.mem s (tBadgeA t0) = b
    · simp only [hm, ↓reduceIte]
      have hb' : d.senderBadge = b.bv := by rw [← hbdg, hm]
      refine WP.spec_mono (badged_deqF hO hF hP he σ0 s0 q0 hR hSR hky hq hnr hQ ht0T hkt hst hbe hb'
        (by rw [hnx, hnext]) (by rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac) hon hinc hfail K hqs
        M hbq hsub) ?_
      rintro r ⟨x', rfl, hI, hf⟩
      exact ⟨hI, by rw [hf, hfuel1]; scalar_tac⟩
    · simp only [hm, ↓reduceIte, WP.spec_ok]
      have hkq : rrb e b (specPtr t0) σ' = ({((), σ')}, False) :=
        rrb_keep_eq hkt hst (fun h => hm (eq_of_bv (hbdg.trans h)))
      refine ⟨⟨σ', y, kept ++ [t0], rest', hR, hSR, hky, by rw [hq]; simp, hnr, by rw [hnx, hnext], ?_,
        fun t ht hT => hon t (List.mem_cons_of_mem _ ht) hT, ?_, ?_, K, fun t ht => hqs t (by simpa using ht), M,
        hbq, hsub⟩, ?_⟩
      · rw [hfuel1]; simp only [List.length_cons] at hlen; scalar_tac
      · exact fun z hz => hinc z (mapMx_cons_mem (g := rrb e b) (l := rest'.map specPtr)
          (rrb_keep_mem hkt hst (fun h => hm (eq_of_bv (hbdg.trans h)))) z hz)
      · exact fun hw => mapMx_cons_fail (l := rest'.map specPtr) (by rw [hkq]; exact fun h => h)
          (by rw [hkq]; rfl) (hfail hw)
      · rw [hfuel1]; scalar_tac

set_option maxHeartbeats 4000000 in
/-- **`cancel_badged_sends` refines `cancel_badged_sends`** on `EpStateRel ∧ SR` (`cancel_badged_rel`), with the write
set inside `Q`, the keep, `BlkMonoA`, and the queue facts. -/
theorem cancel_badged_relF (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {e : U64} (he : e ∈ E) (b : U64)
    (hon : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue →
      L.mem s (affA t) = L.cpu s)
    {Q : Set U64} (hQs : ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → ∀ t ∈ T, specPtr t ∈ z.epQueue → t ∈ Q) :
    endpoint.cancel_badged_sends st s e b ⦃ s' => ¬ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ).1 ∧
      EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ LKeepA st R Wr Q e σ s σ' s' ∧ BlkMonoA (specPtr e) σ σ' ∧
      (∀ y, σ.kheap (specPtr e) = some (.endpoint y) → ∀ r ∈ y.epQueue,
        NoBA σ' r ∨ ∃ y', σ'.kheap (specPtr e) = some (.endpoint y') ∧ r ∈ y'.epQueue) ∧
      (∀ y, σ.kheap (specPtr e) = some (.endpoint y) →
        ∃ y', σ'.kheap (specPtr e) = some (.endpoint y') ∧ y'.epQueue.Sublist y.epQueue) ⦄ := by
  obtain ⟨y, hky, hEP⟩ := hR.ep e he
  have same : ∀ y0, σ.kheap (specPtr e) = some (.endpoint y0) → ∀ r ∈ y0.epQueue,
      NoBA σ r ∨ ∃ y', σ.kheap (specPtr e) = some (.endpoint y') ∧ r ∈ y'.epQueue :=
    fun y0 h r hr => Or.inr ⟨y0, h, hr⟩
  have sameS : ∀ y0, σ.kheap (specPtr e) = some (.endpoint y0) →
      ∃ y', σ.kheap (specPtr e) = some (.endpoint y') ∧ y'.epQueue.Sublist y0.epQueue :=
    fun y0 h => ⟨y0, h, List.Sublist.refl _⟩
  unfold endpoint.cancel_badged_sends
  step with obj.Ep.state.spec as ⟨i, hi⟩
  rw [epState_eq] at hi
  have hsp : Fl4SpecA64.cancelBadgedSends (Z := Unit) (specPtr e) b.bv σ = (match y with
        | .sendEP queue => (do
            Fl4Spec.NonDet.mapMx (fun t => Fl4SpecA64.removeAndRestartBadgedThread t (specPtr e) b.bv) queue
            Fl4SpecA64.rescheduleRequired)
        | _ => return ()) σ := by
    unfold Fl4SpecA64.cancelBadgedSends
    rw [nd_bind_one (getEndpoint_eq hky)]
    rfl
  cases y with
  | idleEP =>
    have h0 : i ≠ obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]; decide
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR, LKeepA.refl σ s, BlkMonoA.refl _ σ, same, sameS⟩
  | recvEP q =>
    have h0 : i ≠ obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]; decide
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨by rw [hsp]; exact fun h => h, σ, by rw [hsp]; rfl, hR, hSR, LKeepA.refl σ s, BlkMonoA.refl _ σ, same, sameS⟩
  | sendEP q =>
    have h0 : i = obj.EP_SEND := by rw [hi, hEP.1, ep_state_vals.2.1]
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, xs, -, hqx, hQ, -⟩ := hEP
    step with endpoint.get_queue.spec as ⟨qq, hqq⟩
    have hfuel : layout.WALK_FUEL.val = 2 ^ 64 - 1 := by simp [layout.WALK_FUEL, U64.rMax]
    have hI0 : BInvF st T E R Bf SR Wr Q e b σ s q (s, qq.head, layout.WALK_FUEL) :=
      ⟨σ, .sendEP q, [], xs, hR, hSR, hky, by rw [hqx]; rfl, (fun q' e' => by cases e'),
        by rw [hqq, epQ_eq, hQ.head], by rw [hfuel]; exact len_le_max xs hQ.nodup (hQ.ne0 hP.tcb),
        fun t ht hT => hon _ hky t hT (by show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        fun z hz => by rw [hqx]; exact hz, fun h => by rw [← hqx]; exact h, LKeepA.refl σ s,
        fun t ht => hQs _ hky t (hQ.mem t ht) (by show specPtr t ∈ q; rw [hqx]; exact List.mem_map.2 ⟨t, ht, rfl⟩),
        BlkMonoA.refl _ σ, fun r hr => Or.inr hr, List.Sublist.refl _⟩
    refine WP.spec_bind (badged_loopF hO hF hP he σ s q _ hI0) ?_
    rintro s1 ⟨hnf, σf, hmf, hRf, hSf, Kf, Mf, yf, hkf, hbf, hsf⟩
    refine WP.spec_mono (WP.spec_and (hO.reschedule s1 σf hRf hSf) (hF.reschedule s1 σf hRf hSf)) ?_
    rintro s2 ⟨⟨hnr2, σr, hrs, hf2, hv2, hS2⟩, hw2⟩
    have Ms : BlkMonoA (specPtr e) σf σr := BlkMonoA.of_scOnly rescheduleRequired_tkA σf ((), σr) hrs
    have hkr : σr.kheap (specPtr e) = some (.endpoint yf) :=
      (rescheduleRequired_tkA σf ((), σr) hrs).1 _ _ hkf (fun _ _ e => by cases e)
    refine ⟨?_, σr, ?_, hRf.frame hP hf2 hv2, hS2,
      ⟨Kf.keep.trans (rescheduleRequired_epkA hrs), Kf.sz.trans (rescheduleRequired_ssz hrs),
        FpEA.trans hF.to0 Kf.fp Kf.sz (FpEA.of_wr hw2), fun m n h => (Kf.inv m n h).reschedule hrs⟩,
      Mf.trans Ms, fun y0 hy0 r hr => ?_, fun y0 hy0 => ?_⟩
    · rw [hsp]
      exact fun h => hnr2 (Det.detAt_bind_fail ((Det.det_mapMx (fun a => Det.det_removeAndRestartBadged a _ _) q).at σ)
        hnf hmf h)
    · rw [hsp]
      exact ⟨((), σf), hmf, hrs⟩
    · rw [hky] at hy0; cases hy0
      rcases hbf r hr with h | h
      · exact Or.inl (h.mono Ms)
      · exact Or.inr ⟨yf, hkr, h⟩
    · rw [hky] at hy0; cases hy0
      exact ⟨yf, hkr, hsf⟩

end

end

end Fl4ProofsA64.P3.Endp
