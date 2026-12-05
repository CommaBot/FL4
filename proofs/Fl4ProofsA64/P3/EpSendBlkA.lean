/-
P3 (aarch64, A64-P3-IPC gen 12): **`send_ipc` on an idle endpoint or one with waiting senders refines l4v
`send_ipc`** (`Z = Unit`; x86 `P3/EpAppend` and `P3/EpBlock`, ported; FL4's AArch64 `send_ipc` / `ep_append` are
the x86 text):

* `TcbRelE.restateA` (x86 `TcbRelE.restate`): a TCB's relation from its state part and memory that agrees on the
  other fields (`TStatA`);
* `CanBlockA` / `epIns_eqA` / `stOf_canBlockA` (x86 `CanBlock` / `epIns_eq` / `stOf_canBlock`) and
  **`ep_append_relA`** (x86 `ep_append_rel`): FL4's `ep_append` (`append_by_prio`) of a thread blocked on `e`
  refines `tcb_ep_append` (`tcb_append`, equal on priority-sorted queues; P3/NtfnBlockA's `specIns_map`), one
  `SchedOpsEA.stable` step (an endpoint write blocks no thread);
* `queue_sameA` / `sorted_transferA` (sortedness carried to a state with the same endpoint and priorities),
  `block_send_writesA` (the four TCB words of a blocking send), and **`send_ipc_blockA`**: a blocking send sets the
  thread `BlockedOnSend e ⦇badge, canGrant, canGrantReply, isCall⦈` (the gen-12 law **`SchedOpsEA.block`**:
  the sender, the current thread, blocks; its scheduler facts `SndRunA`, `RelIfBound` by `SchedOpsEA.rd`), then
  `schedule_tcb` ↔ `set_thread_state_act`, then `ep_append_relA`: the endpoint becomes `SendEP`;
  **`send_ipc_noblockA`**: a non-blocking send does nothing, as the spec.

In both the spec has exactly one outcome and does not fail. Case selectors / placement (no named premise): `EPlaced`,
`CanBlockA false` (the endpoint is idle or has senders), `SndRunA` (the sender is the running thread: runnable, in no
scheduler queue, not the switch target, not idle; P3/NtfnBlockA's `hRun` / `hNQ` / `hsane` / `hnidle`), `hsort` (the
queue is priority-sorted: A64 P1's `PrioSorted`, kept by `append_by_prio`).
-/
import Fl4ProofsA64.P3.EpSendRecvA
import Fl4ProofsA64.P3.NtfnBlockA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

section
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- The fields of a TCB the IPC state does not involve: registers, bound notification, fault, priority. -/
def TStatA (t b : U64) : Prop := TF t b ∧ (b.val < t.val + 3328 ∨ t.val + 3368 ≤ b.val)

/-- A TCB's relation, from its state part and memory that agrees on the other fields (x86 `TcbRelE.restate`). -/
theorem TcbRelE.restateA {m m' : U64 → U64} {t : U64} {x x' : Fl4SpecA64.Tcb} (ht : TcbAddr t)
    (h : TcbRelE R m t x) (hA : Agree m m' (TStatA t))
    (e1 : x'.tcbArch.tcbContext.userRegs = x.tcbArch.tcbContext.userRegs) (e2 : x'.tcbPriority = x.tcbPriority)
    (e3 : x'.tcbFault = x.tcbFault) (e4 : x'.tcbBoundNotification = x.tcbBoundNotification)
    (hst : (m' (stA t)).val = tsCode x'.tcbState)
    (hblk : ∀ e, Fl4SpecA64.epBlocked x'.tcbState = some e → specPtr (m' (tBlockA t)) = e)
    (hsend : ∀ e d, x'.tcbState = .blockedOnSend e d → (m' (tBadgeA t)).bv = d.senderBadge ∧
      m' (tFlagsA t) = flagsOf d)
    (hrecv : ∀ e r d, x'.tcbState = .blockedOnReceive e r d → optRef (m' (tReplyA t)) = r ∧
      (r ≠ none → m' (tReplyA t) ∈ R))
    (hrep : ∀ r, x'.tcbState = .blockedOnReply r → specPtr (m' (tReplyA t)) = r) :
    TcbRelE R m' t x' := by
  have g : ∀ {b}, Aligned b ∧ TF t b → (b.val < t.val + 3328 ∨ t.val + 3368 ≤ b.val) → m' b = m b :=
    fun hb hv => hA _ hb.1 ⟨hb.2, hv⟩
  refine ⟨hst, hblk, hsend, hrecv, hrep, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g (a_reg ht r) (by rw [regA_val ht (regIdxA_lt r)]; have := regIdxA_lt r; omega), e1]; exact h.regs r
  · rw [g (a_prio ht) (by rw [val_prio ht]; omega), e2]; exact h.prio
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega), e3]; exact h.fault0
  · rw [g (a_fault ht) (by rw [val_fault ht]; omega), e3]; exact h.faultT
  · rw [g (a_bound ht) (by rw [val_bound ht]; omega), e4]; exact h.bound
  · rw [e3]
    exact h.faultR.congr (g (a_fault ht) (by rw [val_fault ht]; omega)) (g (a_fw0 ht) (by rw [val_fw0 ht]; omega))
      (g (a_fw1 ht) (by rw [val_fw1 ht]; omega)) (g (a_lf ht) (by rw [val_lf ht]; omega))
      (g (a_lf0 ht) (by rw [val_lf0 ht]; omega)) (g (a_lf1 ht) (by rw [val_lf1 ht]; omega))
      (g (a_fw2 ht) (by rw [val_fw2 ht]; omega))

/-- The endpoints a thread can block on: idle, or already queued the same way. -/
def CanBlockA (isRecv : Bool) : Fl4SpecA64.Endpoint → Prop
  | .idleEP => True
  | .sendEP _ => isRecv = false
  | .recvEP _ => isRecv = true

theorem epIns_eqA {x : Fl4SpecA64.Endpoint} {isRecv : Bool} (h : CanBlockA isRecv x) (q : List Fl4SpecA64.ObjRef) :
    Fl4SpecA64.updateEpQueue x q isRecv = if isRecv then .recvEP q else .sendEP q := by
  cases x <;> cases isRecv <;> simp [CanBlockA] at h <;> rfl

theorem stOf_canBlockA {m : U64 → U64} {e : U64} {x : Fl4SpecA64.Endpoint} {isRecv : Bool} (h : EpObjRel m T e x)
    (hc : CanBlockA isRecv x) :
    ∀ y ∈ x.epQueue, ∃ y', y = specPtr y' ∧ QueuedOn m e (if isRecv then 3 else 4) y' := by
  intro y hy
  cases x with
  | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at hy
  | sendEP q =>
    simp only [CanBlockA] at hc; subst hc
    obtain ⟨-, xs, -, rfl, -, h3⟩ := h
    simp only [Fl4SpecA64.Endpoint.epQueue, List.mem_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', rfl, h3 y' hy'⟩
  | recvEP q =>
    simp only [CanBlockA] at hc; subst hc
    obtain ⟨-, xs, -, rfl, -, h3⟩ := h
    simp only [Fl4SpecA64.Endpoint.epQueue, List.mem_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨y', rfl, h3 y' hy'⟩

/-- The queue of a related endpoint is the list of the relation, in any related state where the endpoint is the
same. -/
theorem queue_sameA {m m' : U64 → U64} {e : U64} {x : Fl4SpecA64.Endpoint} (hT : TcbPlaced T)
    (h : EpObjRel m T e x) (h' : EpObjRel m' T e x) {xs : List U64}
    (hq : QueueRel m' T .Ep (qOf m' e) xs) : QueueRel m T .Ep (qOf m e) xs := by
  obtain ⟨ys, hy1, hy2, -⟩ := h.queue
  obtain ⟨zs, hz1, hz2, -⟩ := h'.queue
  have e1 : xs = zs := hq.unique hT hz1
  have e2 : zs = ys := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (hz2.symm.trans hy2)
  rw [e1, e2]; exact hy1

/-- Sortedness carries over to a state with the same endpoint and priorities. -/
theorem sorted_transferA {m m' : U64 → U64} {e : U64} {x : Fl4SpecA64.Endpoint} (hT : TcbPlaced T)
    (h : EpObjRel m T e x) (h' : EpObjRel m' T e x) (hpr : ∀ y ∈ T, m' (prioA y) = m (prioA y))
    (hsort : ∀ xs, QueueRel m T .Ep (qOf m e) xs → PrioSorted (fun y => m (prioA y)) xs) :
    ∀ xs, QueueRel m' T .Ep (qOf m' e) xs → PrioSorted (fun y => m' (prioA y)) xs := by
  intro xs hq
  have hq0 := queue_sameA hT h h' hq
  exact prioSorted_congr (hsort xs hq0) fun y hy => hpr y (hq.mem y hy)

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {SR : S → Fl4SpecA64.State Unit → Prop}

/-- **`ep_append`** of a thread blocked on `e` refines `tcb_ep_append` (x86 `ep_append_rel`). -/
theorem ep_append_relA0 (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} (he : e ∈ E)
    {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x)) (isRecv : Bool)
    (hc : CanBlockA isRecv x) (htq : specPtr t ∉ x.epQueue)
    (htst : (L.mem s (stA t)).val = if isRecv then 3 else 4) (htb : L.mem s (tBlockA t) = e)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs) :
    endpoint.ep_append st s e t (if isRecv then obj.EP_RECV else obj.EP_SEND) ⦃ s' =>
      ∃ σ', Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) isRecv σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ⦄ := by
  have hx := hR.at_ep he hk
  have hxt := hR.at_tcb ht hkt
  obtain ⟨xs, hQ, hxs, hB⟩ := hx.queue
  have htxs : t ∉ xs := fun h => htq (by rw [hxs]; exact List.mem_map_of_mem h)
  have hsorted := hsort xs hQ
  refine WP.spec_mono (ep_append_full hP s he t _ xs hQ ht htxs) ?_
  rintro s' ⟨hA1, hA2, hA3, hA4⟩
  set ys := insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t xs
  -- the spec
  have hq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y := by
    intro y hy
    rw [hxs] at hy
    obtain ⟨y', hy'x, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, hz, -⟩ := hR.tcb y' (hQ.mem y' hy'x)
    exact ⟨z, hz, by simp [prioOf, hz]⟩
  have hlist : specIns x.epQueue (prioOf σ) xt.tcbPriority (specPtr t) = ys.map specPtr := by
    rw [hxs]
    exact specIns_map hsorted hxt.prio fun y hy => by
      obtain ⟨z, hz, hzr⟩ := hR.tcb y (hQ.mem y hy)
      exact ⟨z, hz, hzr.prio⟩
  refine ⟨_, by rw [tcbEpAppend_eq hk hkt (prioOf σ) hq, hlist], ?_, ?_, hA4⟩
  · -- the relation
    refine hR.upd_ep hP he _ (hA3.mono fun b ⟨h1, h2, h3⟩ => ⟨h2, fun ⟨w, hw, hl⟩ => h3 ⟨w, ?_, ?_, hl⟩⟩) ?_
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ht
      · exact hQ.mem w hw
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact htb
      · exact (hB w hw).1
    rw [epIns_eqA (show CanBlockA isRecv x from hc)]
    have hmem : ∀ y ∈ ys, y = t ∨ y ∈ xs := fun y hy => mem_insPrio_sorted hsorted hy
    have hyT : ∀ y ∈ ys, y ∈ T := fun y hy => by
      rcases hmem y hy with rfl | hy'
      · exact ht
      · exact hQ.mem y hy'
    have hst : ∀ y ∈ ys, QueuedOn (L.mem s') e (if isRecv then 3 else 4) y := by
      intro y hy
      have hya := hP.tcb y (hyT y hy)
      have nst : ¬ EW e (stA y) ∧ ¬ ∃ w ∈ t :: xs, TL w (stA y) := by
        refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
        · have := hP.et e he y (hyT y hy); unfold EW at hw; rw [val_st hya] at hw; omega
        · by_cases ew : w = y
          · subst ew; exact hl.not_tf (a_st hya).2
          · have hwT : w ∈ T := by
              rcases List.mem_cons.1 hw with rfl | hw
              · exact ht
              · exact hQ.mem w hw
            have := tcb_disj hP hwT (hyT y hy) (Ne.symm ew); unfold TL at hl; rw [val_st hya] at hl; omega
      have nbl : ¬ EW e (tBlockA y) ∧ ¬ ∃ w ∈ t :: xs, TL w (tBlockA y) := by
        refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
        · have := hP.et e he y (hyT y hy); unfold EW at hw; rw [val_blk hya] at hw; omega
        · by_cases ew : w = y
          · subst ew; exact hl.not_tf (a_blk hya).2
          · have hwT : w ∈ T := by
              rcases List.mem_cons.1 hw with rfl | hw
              · exact ht
              · exact hQ.mem w hw
            have := tcb_disj hP hwT (hyT y hy) (Ne.symm ew); unfold TL at hl; rw [val_blk hya] at hl; omega
      rw [QueuedOn, hA3 _ (a_st hya).1 nst, hA3 _ (a_blk hya).1 nbl]
      rcases hmem y hy with rfl | hy'
      · exact ⟨htst, htb⟩
      · obtain ⟨y'', e1, hq''⟩ := stOf_canBlockA hx hc (specPtr y) (by rw [hxs]; exact List.mem_map_of_mem hy')
        have : y = y'' := specPtr_inj e1
        subst this
        exact hq''
    have hne : ys ≠ [] := insPrio_ne_nil hsorted
    cases isRecv with
    | true =>
      refine ⟨?_, ys, hne, rfl, hA1, fun y hy => by simpa using hst y hy⟩
      rw [hA2]; simp only [↓reduceIte, ep_state_vals]; decide
    | false =>
      refine ⟨?_, ys, hne, rfl, hA1, fun y hy => by simpa using hst y hy⟩
      rw [hA2]; simp only [Bool.false_eq_true, ↓reduceIte, ep_state_vals]; decide
  · exact hO.stable _ _ _ _ hSR hA4 (EpStep.ep hk) (NoBlockE.updO _ _ fun _ h => by cases h)

/-- `ep_append_relA0` from `SchedOpsEA`. -/
theorem ep_append_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} (he : e ∈ E)
    {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x)) (isRecv : Bool)
    (hc : CanBlockA isRecv x) (htq : specPtr t ∉ x.epQueue)
    (htst : (L.mem s (stA t)).val = if isRecv then 3 else 4) (htb : L.mem s (tBlockA t) = e)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs) :
    endpoint.ep_append st s e t (if isRecv then obj.EP_RECV else obj.EP_SEND) ⦃ s' =>
      ∃ σ', Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) isRecv σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ⦄ :=
  ep_append_relA0 hO.to0 hP s σ hR hSR ht hkt he hk isRecv hc htq htst htb hsort

end

end

/-! ## The spec side -/

section Spec
open Fl4SpecA64 Fl4Spec

theorem sendIpc_noblockA {σ : State Unit} {e : ObjRef} {x : Endpoint} (hk : σ.kheap e = some (.endpoint x))
    (hc : CanBlockA false x) (call : Bool) (badge : Badge) (g gr d : Bool) (t : ObjRef) :
    sendIpc (Z := Unit) false call badge g gr d t e σ = ({((), σ)}, False) := by
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases x with
  | idleEP => rfl
  | sendEP q => rfl
  | recvEP q => simp [CanBlockA] at hc

theorem sendIpc_blockA {σ : State Unit} {e : ObjRef} {x : Endpoint} (hk : σ.kheap e = some (.endpoint x))
    (hc : CanBlockA false x) (call : Bool) (badge : Badge) (g gr d : Bool) (t : ObjRef) :
    sendIpc (Z := Unit) true call badge g gr d t e σ = sendIpcBlocked t e badge g gr call σ := by
  unfold sendIpc
  rw [nd_bind_one (getEndpoint_eq hk)]
  cases x with
  | idleEP => rfl
  | sendEP q => rfl
  | recvEP q => simp [CanBlockA] at hc

end Spec

/-! ## `send_ipc` -/

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → Fl4SpecA64.State Unit → Prop}
  {Wr : Fl4SpecA64.State Unit → S → U64 → Prop}

theorem flags_eqA (g gr c : Bool) :
    ((if g then endpoint.FLAG_GRANT else 0#u64) ||| (if gr then endpoint.FLAG_GRANT_REPLY else 0#u64)) |||
      (if c then endpoint.FLAG_CALL else 0#u64) =
    flagsOf { senderBadge := 0, senderCanGrant := g, senderCanGrantReply := gr, senderIsCall := c } := by
  unfold endpoint.FLAG_GRANT endpoint.FLAG_GRANT_REPLY endpoint.FLAG_CALL flagsOf; rfl

theorem twf_ofA {t b : U64} (k : Nat) (hv : b.val = t.val + k) (hk : TWOffN k) : TWF t b :=
  ⟨by omega, by rw [hv, Nat.add_sub_cancel_left]; exact hk⟩

/-- Two writes to distinct aligned words. -/
theorem agree_wr2A {s : S} {a b v w : U64} (ha : Aligned a) (hb : Aligned b) :
    Agree (L.mem s) (L.mem (L.wr (L.wr s a v) b w)) (fun c => c.val ≠ a.val ∧ c.val ≠ b.val) :=
  ((agree_wr (L := L) (s := s) (v := v) ha).mono fun _ h => h.1).trans
    ((agree_wr (L := L) (s := L.wr s a v) (v := w) hb).mono fun _ h => h.2)

/-- The four writes of a blocking send. -/
theorem block_send_writesA (hP : EPlaced T E R Bf) (s : S) {t : U64} (ht : t ∈ T) (e badge f : U64) :
    let s4 := L.wr (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_SEND) (tBlockA t) e) (tBadgeA t) badge)
      (tFlagsA t) f
    Agree (L.mem s) (L.mem s4) (fun b => b.val ≠ t.val + 3328 ∧ b.val ≠ t.val + 3336 ∧ b.val ≠ t.val + 3344 ∧
        b.val ≠ t.val + 3352) ∧
      L.mem s4 (stA t) = sched.TS_BLOCKED_ON_SEND ∧ L.mem s4 (tBlockA t) = e ∧ L.mem s4 (tBadgeA t) = badge ∧
      L.mem s4 (tFlagsA t) = f ∧ WritesIn st s s4 (EWrite T E R Bf) := by
  intro s4
  have hta := hP.tcb t ht
  have a1 := (a_st hta).1; have a2 := (a_blk hta).1; have a3 := (a_badge hta).1; have a4 := (a_flags hta).1
  have v1 := val_st hta; have v2 := val_blk hta; have v3 := val_badge hta; have v4 := val_flags hta
  have g1 := agree_wr2A (L := L) (s := s) (v := sched.TS_BLOCKED_ON_SEND) (w := e) a1 a2
  have g2 := agree_wr2A (L := L) (s := L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_SEND) (tBlockA t) e)
    (v := badge) (w := f) a3 a4
  refine ⟨(g1.mono fun b hb => ?_).trans (g2.mono fun b hb => ?_), ?_, ?_, ?_, ?_, ?_⟩
  · rw [v1, v2]; omega
  · rw [v3, v4]; omega
  · show L.mem (L.wr (L.wr (L.wr (L.wr s _ _) _ _) _ _) _ _) _ = _
    rw [L.mem_wr_ne a4 a1 (by omega), L.mem_wr_ne a3 a1 (by omega), L.mem_wr_ne a2 a1 (by omega),
      L.mem_wr_same a1]
  · show L.mem (L.wr (L.wr (L.wr (L.wr s _ _) _ _) _ _) _ _) _ = _
    rw [L.mem_wr_ne a4 a2 (by omega), L.mem_wr_ne a3 a2 (by omega), L.mem_wr_same a2]
  · show L.mem (L.wr (L.wr (L.wr (L.wr s _ _) _ _) _ _) _ _) _ = _
    rw [L.mem_wr_ne a4 a3 (by omega), L.mem_wr_same a3]
  · exact L.mem_wr_same a4
  · refine (((wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3328 v1 (by unfold TWOffN; omega)) a1 s _).trans
      (wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3336 v2 (by unfold TWOffN; omega)) a2 _ _)).trans
      ((wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3344 v3 (by unfold TWOffN; omega)) a3 _ _).trans
      (wr_ewrite (E := E) (R := R) (Bf := Bf) ht (twf_ofA 3352 v4 (by unfold TWOffN; omega)) a4 _ _))).mono
      fun b hb => ?_
    rcases hb with (hb | hb) | (hb | hb) <;> exact hb

/-- The payload of a blocking send. -/
abbrev sndPlA (badge : Fl4SpecA64.Badge) (g gr call : Bool) : Fl4SpecA64.SenderPayload :=
  { senderBadge := badge, senderCanGrant := g, senderCanGrantReply := gr, senderIsCall := call }

theorem flag_iteA (b : Bool) (v : U64) : (if b then ok v else ok 0#u64 : Result U64) = ok (if b then v else 0#u64) := by
  cases b <;> rfl

/-- The blocking send's four TCB words: related to the spec's TCB `BlockedOnSend e d'`, and `SR` kept by
`SchedOpsEA.block` (the sender, the current thread, blocks; `RelIfBound` by `SchedOpsEA.rd`). A separate
declaration (kernel cost). -/
theorem block_send_relA (hO : SchedOpsEA st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt) (e badge f : U64) (d' : Fl4SpecA64.SenderPayload)
    (hb : d'.senderBadge = badge.bv) (hfv : f = flagsOf d') :
    EpStateRel T E R Bf (L.mem (L.wr (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_SEND) (tBlockA t) e)
        (tBadgeA t) badge) (tFlagsA t) f))
      (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnSend (specPtr e) d' })) ∧
    SR (L.wr (L.wr (L.wr (L.wr s (stA t) sched.TS_BLOCKED_ON_SEND) (tBlockA t) e) (tBadgeA t) badge) (tFlagsA t) f)
      (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnSend (specPtr e) d' })) := by
  have hxt := hR.at_tcb ht hkt
  have hta := hP.tcb t ht
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hq := not_queued_codeA hR ht hkt (runnable_codeA hrun)
  have hRB : RelIfBound σ (specPtr t) := hO.rd _ _ _ _ hSR hkt (Or.inl hrun)
  obtain ⟨hA4, r1, r2, r3, r4, hW4⟩ := block_send_writesA (L := L) hP s ht e badge f
  have v1 := val_st hta; have v2 := val_blk hta; have v3 := val_badge hta; have v4 := val_flags hta
  refine ⟨?_, hO.block _ _ _ _ t hSR hNQ hRB hsane hni hW4 (EpStep.tcb hkt _ xt.tcbArch)
    fun p x' y' h1 h2 hp => ?_⟩
  · refine hR.upd_tcb hP ht _ (hA4.mono fun b hb => ?_) (Or.inl hq) ?_
    · have n1 : b.val ≠ (stA t).val := fun h => hb.2 (TF.of_val (a_st hta).2 h)
      have n2 : b.val ≠ (tBlockA t).val := fun h => hb.2 (TF.of_val (a_blk hta).2 h)
      have n3 : b.val ≠ (tBadgeA t).val := fun h => hb.2 (TF.of_val (a_badge hta).2 h)
      have n4 : b.val ≠ (tFlagsA t).val := fun h => hb.2 (TF.of_val (a_flags hta).2 h)
      omega
    refine hxt.restateA hta (hA4.mono fun b hb => ?_) rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
    · have := hb.2; omega
    · rw [r1]; unfold sched.TS_BLOCKED_ON_SEND; rfl
    · intro e' h
      simp only [Fl4SpecA64.epBlocked, Option.some.injEq] at h
      subst h; rw [r2]
    · intro e' d'' h
      simp only [Fl4SpecA64.ThreadState.blockedOnSend.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨by rw [r3, hb], by rw [r4, hfv]⟩
    · intro e' r d'' h; cases h
    · intro r h; cases h
  · rw [updK_kheap, Function.update_of_ne hp, h1] at h2
    injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩

/-- FL4's blocking send after the endpoint's state word (a separate declaration): the four words
(`block_send_relA`), `schedule_tcb`, then `ep_append_relA`; against `tcb_ep_append` at the `stsAct` state. -/
theorem send_block_keyA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs)
    (call : Bool) (badge : U64) (g gr : Bool) :
    (do
      let s1 ← obj.Tcb.set_state st t s sched.TS_BLOCKED_ON_SEND
      let s2 ← obj.Tcb.set_block_obj st t s1 e
      let s3 ← obj.Tcb.set_block_badge st t s2 badge
      let i ← ok (if g = true then endpoint.FLAG_GRANT else 0#u64)
      let i1 ← ok (if gr = true then endpoint.FLAG_GRANT_REPLY else 0#u64)
      let i2 ← lift (i ||| i1)
      let i3 ← ok (if call = true then endpoint.FLAG_CALL else 0#u64)
      let f ← lift (i2 ||| i3)
      let s4 ← obj.Tcb.set_block_flags st t s3 f
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ r => r.2 = a ∧
      ∃ σ', Fl4SpecA64.tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) false
        (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) }))
          (specPtr t)) = ({((), σ')}, False) ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧
        FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hx := hR.at_ep he hk
  have hta := hP.tcb t ht
  have htq : specPtr t ∉ x.epQueue := not_queued_codeA hR ht hkt (runnable_codeA hsr.1) e he x hk
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  step with obj.Tcb.set_block_obj.spec as ⟨s2, hs2⟩
  step with obj.Tcb.set_block_badge.spec as ⟨s3, hs3⟩
  simp only [lift, bind_ok]
  step with obj.Tcb.set_block_flags.spec as ⟨s4, hs4⟩
  subst hs1 hs2 hs3 hs4
  obtain ⟨hA4, r1, r2, -, -, hW4⟩ := block_send_writesA (E := E) (R := R) (Bf := Bf) (L := L) hP s ht e badge
    (((if g = true then endpoint.FLAG_GRANT else 0#u64) ||| (if gr = true then endpoint.FLAG_GRANT_REPLY else 0#u64))
      ||| (if call = true then endpoint.FLAG_CALL else 0#u64))
  obtain ⟨hR1, hSR1⟩ := block_send_relA hO hP s σ hR hSR ht hkt hsr e badge
    (((if g = true then endpoint.FLAG_GRANT else 0#u64) ||| (if gr = true then endpoint.FLAG_GRANT_REPLY else 0#u64))
      ||| (if call = true then endpoint.FLAG_CALL else 0#u64))
    (sndPlA badge.bv g gr call) rfl
    (by rw [flags_eqA]; rfl)
  refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s5 ⟨⟨hf5, hS5⟩, hw5⟩
  have hR2 : EpStateRel T E R Bf (L.mem s5) (stsAct (updK σ (specPtr t)
      (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) })) (specPtr t)) :=
    hR1.frame hP hf5 (KView.stsAct' _ _)
  have hnt : specPtr e ≠ specPtr t := kheap_ne hk hkt (fun _ h1 h2 => by subst h1; cases h2)
  have hk2 : (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) }))
      (specPtr t)).kheap (specPtr e) = some (.endpoint x) := by
    rw [stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt2 : (stsAct (updK σ (specPtr t) (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) }))
      (specPtr t)).kheap (specPtr t) = some (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) }) := by
    rw [stsAct_kheap, updK_kheap, Function.update_self]
  have hpr : ∀ y ∈ T, L.mem s5 (prioA y) = L.mem s (prioA y) := by
    intro y hy
    have hya := hP.tcb y hy
    rw [hf5 _ (a_prio hya).1 (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl (a_prio hya).2⟩)))]
    refine hA4 _ (a_prio hya).1 ?_
    have := val_prio hya
    by_cases eyt : y = t
    · subst eyt; omega
    · have := tcb_disj hP ht hy eyt; omega
  have hsort5 := sorted_transferA hP.tcb hx (hR2.at_ep he hk2) hpr hsort
  have htst : (L.mem s5 (stA t)).val = if false = true then 3 else 4 := by
    rw [hf5 _ (a_st hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_st hta).2⟩))), r1]
    unfold sched.TS_BLOCKED_ON_SEND; rfl
  have htb : L.mem s5 (tBlockA t) = e := by
    rw [hf5 _ (a_blk hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_blk hta).2⟩))), r2]
  have happ := ep_append_relA hO hP s5 _ hR2 hS5 ht hkt2 he hk2 false hc htq htst htb hsort5
  simp only [Bool.false_eq_true, ↓reduceIte] at happ
  refine WP.spec_bind happ ?_
  rintro s6 ⟨σ', hσ', hR', hS', hW6⟩
  rw [WP.spec_ok]
  have hfp5 : FpA st T E R Bf Wr σ _ s5 :=
    FpA.trans hF (FpA.of_ew hW4) (ssz_updK_tcb σ (specPtr t) _) (FpA.of_wr hw5)
  exact ⟨rfl, σ', hσ', hR', hS',
    FpA.trans hF hfp5 ((ssz_updK_tcb σ (specPtr t) _).trans (ssz_stsAct _ _))
      (FpA.of_ew (σ := stsAct (updK σ (specPtr t)
        (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) })) (specPtr t)) hW6)⟩

/-- **Blocking send** on an idle endpoint or one with waiting senders (x86 `send_ipc_block`): the four TCB words and
`SchedOpsEA.block` (the sender blocks), `schedule_tcb`, then `ep_append_relA` (`send_block_keyA`). -/
theorem send_ipc_blockA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → PrioSorted (fun y => L.mem s (prioA y)) xs)
    (call : Bool) (badge : U64) (g gr d : Bool) :
    endpoint.send_ipc st ar s a true call badge g gr d t e ⦃ r => r.2 = a ∧
      ∃ σ', Fl4SpecA64.sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
        ({((), σ')}, False) ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧ FpA st T E R Bf Wr σ s r.1 ⦄ := by
  have hx := hR.at_ep he hk
  have hspec : Fl4SpecA64.sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
      Fl4SpecA64.tcbEpAppend (specPtr t) (specPtr e) false (stsAct (updK σ (specPtr t)
        (.tcb { xt with tcbState := .blockedOnSend (specPtr e) (sndPlA badge.bv g gr call) }))
        (specPtr t)) := by
    rw [sendIpc_blockA hk hc]
    unfold Fl4SpecA64.sendIpcBlocked
    rw [nd_bind_one (setThreadState_eq _ hkt)]
  rw [hspec]
  have key := send_block_keyA hO hF hP s a σ hR hSR ht hkt hsr he hk hc hsort call badge g gr
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  subst hst0
  rw [epState_eq]
  cases x with
  | idleEP =>
    rw [hx.1, if_pos ep_state_vals.1.symm]
    simp only [↓reduceIte, flag_iteA]
    exact key
  | sendEP q =>
    rw [hx.1, if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.1.symm]
    simp only [↓reduceIte, flag_iteA]
    exact key
  | recvEP q => simp [CanBlockA] at hc

/-- **Non-blocking send** on an idle endpoint or one with waiting senders: nothing happens (x86
`send_ipc_noblock`). -/
theorem send_ipc_noblockA (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ)
    {e : U64} (he : e ∈ E) {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x) (call : Bool) (badge : U64) (g gr d : Bool) (t : U64) :
    endpoint.send_ipc st ar s a false call badge g gr d t e ⦃ r => r = (s, a) ∧
      Fl4SpecA64.sendIpc (Z := Unit) false call badge.bv g gr d (specPtr t) (specPtr e) σ = ({((), σ)}, False) ⦄ := by
  have hx := hR.at_ep he hk
  have hspec := sendIpc_noblockA hk hc call badge.bv g gr d (specPtr t)
  unfold endpoint.send_ipc
  step with obj.Ep.state.spec as ⟨st0, hst0⟩
  subst hst0
  rw [epState_eq]
  cases x with
  | idleEP =>
    rw [hx.1, if_pos ep_state_vals.1.symm]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, hspec⟩
  | sendEP q =>
    rw [hx.1, if_neg (by rw [ep_state_vals.1]; decide), if_pos ep_state_vals.2.1.symm]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, hspec⟩
  | recvEP q => simp [CanBlockA] at hc

end

end

end Fl4ProofsA64.P3.Endp
