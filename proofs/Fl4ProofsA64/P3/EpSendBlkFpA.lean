/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **the blocking `send_ipc` with its spec outcome and its narrow write set**,
the sibling of `EpSendBlkA.send_ipc_blockA` (whose footprint `FpA` covers the links and block word of every TCB).

* `blkSendA`: the spec's state after a blocking send (sender `BlockedOnSend`, `set_thread_state_act`, the sender
  inserted by priority into the endpoint's queue).
* `BlkSendFpA`: the words FL4 writes: the sender's four blocking words, the endpoint, the `Ep` links of the sender and
  of the threads already blocked on the endpoint, scheduler words.
* **`send_ipc_block_genA`**: over any scheduler relation `SR` that the endpoint code keeps (`SchedOpsE0A`), with the
  relation after the four words given by the caller.
* **`send_ipc_block_fpA`**: from `SchedSRA` (`IpcSchedRelA`).
* **`send_ipc_block_tmoA`**: from `SchedSRB … t` (the timeout fault send after the charge head: the sender's SC is
  exhausted). A sender blocked with a timeout fault is outside `inClassR`, so the relation closes to `SchedSRA`.

No named premise. New module.
-/
import Fl4ProofsA64.P3.EpSendBlkA
import Fl4ProofsA64.P3.EpSendTmoBA
import Fl4ProofsA64.P3.IpcScPushTopA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

attribute [local irreducible] stsAct updK

/-- The sender's TCB after a blocking send on `e`. -/
abbrev blkTcbA (xt : Tcb) (e : ObjRef) (pl : SenderPayload) : Tcb := { xt with tcbState := .blockedOnSend e pl }

/-- **The spec's state after a blocking send** (module docstring). -/
def blkSendA (σ : State Unit) (t e : ObjRef) (x : Endpoint) (xt : Tcb) (pl : SenderPayload) : State Unit :=
  updK (stsAct (updK σ t (.tcb (blkTcbA xt e pl))) t) e
    (.endpoint (.sendEP (specIns x.epQueue (prioOf σ) xt.tcbPriority t)))

/-- The spec's append at the state after `set_thread_state_act`. A separate declaration (kernel cost). -/
theorem blk_append_specA {σ σ1 : State Unit} {t e : ObjRef} {x : Endpoint} {xt : Tcb} {pl : SenderPayload}
    (h1 : σ1 = stsAct (updK σ t (.tcb (blkTcbA xt e pl))) t) (hk : σ.kheap e = some (.endpoint x))
    (hkt : σ.kheap t = some (.tcb xt)) (htq : t ∉ x.epQueue) (hc : CanBlockA false x)
    (hmq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y) :
    tcbEpAppend (Z := Unit) t e false σ1 = ({((), blkSendA σ t e x xt pl)}, False) := by
  have hnt : e ≠ t := fun h => by rw [h, hkt] at hk; cases hk
  have hk2 : σ1.kheap e = some (.endpoint x) := by rw [h1, stsAct_kheap, updK_kheap, Function.update_of_ne hnt, hk]
  have hkt2 : σ1.kheap t = some (.tcb (blkTcbA xt e pl)) := by rw [h1, stsAct_kheap, updK_kheap, Function.update_self]
  rw [tcbEpAppend_eq hk2 hkt2 (prioOf σ) (fun y hy => by
    obtain ⟨z, hz, ez⟩ := hmq y hy
    refine ⟨z, ?_, ez⟩
    rw [h1, stsAct_kheap, updK_kheap, Function.update_of_ne (show y ≠ t from fun h => htq (by rw [← h]; exact hy))]
    exact hz), epIns_eqA hc, h1]
  rfl

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {T E R : Set U64}
  {Bf : Set (U64 × Fl4SpecA64.Word)} {SR : S → State Unit → Prop} {Wr : State Unit → S → U64 → Prop}

variable (st T Wr) in
/-- The write set of a blocking send of `t` on the endpoint `e` (module docstring). -/
def BlkSendFpA (σ : State Unit) (s : S) (t e : U64) (b : U64) : Prop :=
  b = stA t ∨ b = tBlockA t ∨ b = tBadgeA t ∨ b = tFlagsA t ∨ EW e b ∨
    (∃ w, (w = t ∨ (w ∈ T ∧ L.mem s (tBlockA w) = e)) ∧ TL w b) ∨ Wr σ s b

/-- **After the four words**: `schedule_tcb`, then `ep_append`, with the narrow write set. -/
theorem blkSend_tailA (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) {m : U64 → U64} (s4 : S) (a : A) (σ1 σ' : State Unit)
    (hR1 : EpStateRel T E R Bf (L.mem s4) σ1) (hSR1 : SR s4 σ1) {t e : U64} (ht : t ∈ T) (he : e ∈ E)
    {x : Endpoint} {xt1 : Tcb} (hk : σ1.kheap (specPtr e) = some (.endpoint x))
    (hkt : σ1.kheap (specPtr t) = some (.tcb xt1)) (hc : CanBlockA false x) (htq : specPtr t ∉ x.epQueue)
    (htst : (L.mem s4 (stA t)).val = 4) (htb : L.mem s4 (tBlockA t) = e)
    (hpr : ∀ y ∈ T, L.mem s4 (prioA y) = m (prioA y)) (hx0 : EpObjRel m T e x)
    (hsort : ∀ xs, QueueRel m T .Ep (qOf m e) xs → P1.PrioSorted (fun y => m (prioA y)) xs)
    {xs : List U64} (hxs : x.epQueue = xs.map specPtr)
    (happ : tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) false (stsAct σ1 (specPtr t)) = ({((), σ')}, False)) :
    (do
      let s5 ← sched.schedule_tcb st s4 t
      let s6 ← endpoint.ep_append st s5 e t obj.EP_SEND
      ok (s6, a)) ⦃ r => r.2 = a ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧
      WritesIn st s4 r.1 (fun b => Wr σ1 s4 b ∨ EW e b ∨ ∃ w ∈ t :: xs, TL w b) ⦄ := by
  have hta := hP.tcb t ht
  refine WP.spec_bind (WP.spec_and (hO.scheduleTcb _ _ t hR1 hSR1 ht) (hF.scheduleTcb _ _ t hR1 hSR1 ht)) ?_
  rintro s5 ⟨⟨hf5, hS5⟩, hw5⟩
  have hR2 : EpStateRel T E R Bf (L.mem s5) (stsAct σ1 (specPtr t)) := hR1.frame hP hf5 (KView.stsAct' _ _)
  have hk2 : (stsAct σ1 (specPtr t)).kheap (specPtr e) = some (.endpoint x) := by rw [stsAct_kheap]; exact hk
  have hkt2 : (stsAct σ1 (specPtr t)).kheap (specPtr t) = some (.tcb xt1) := by rw [stsAct_kheap]; exact hkt
  have hpr5 : ∀ y ∈ T, L.mem s5 (prioA y) = m (prioA y) := by
    intro y hy
    have hya := hP.tcb y hy
    rw [hf5 _ (a_prio hya).1 (Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl (a_prio hya).2⟩)))]
    exact hpr y hy
  have hsort5 := sorted_transferA hP.tcb hx0 (hR2.at_ep he hk2) hpr5 hsort
  have htst5 : (L.mem s5 (stA t)).val = if false = true then 3 else 4 := by
    rw [hf5 _ (a_st hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_st hta).2⟩)))]
    exact htst
  have htb5 : L.mem s5 (tBlockA t) = e := by
    rw [hf5 _ (a_blk hta).1 (Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (a_blk hta).2⟩)))]
    exact htb
  obtain ⟨ys, hQ5, hys, -⟩ := (hR2.at_ep he hk2).queue
  have eys : ys = xs := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (hys.symm.trans hxs)
  have htys : t ∉ ys := fun h => htq (by rw [hys]; exact List.mem_map_of_mem h)
  have happ5 := ep_append_relA0 hO hP s5 _ hR2 hS5 ht hkt2 he hk2 false hc htq htst5 htb5 hsort5
  have hfull := ep_append_full hP s5 he t obj.EP_SEND ys hQ5 ht htys
  simp only [Bool.false_eq_true, ↓reduceIte] at happ5
  refine WP.spec_bind (WP.spec_and happ5 hfull) ?_
  rintro s6 ⟨⟨σ2, hσ2, hR', hS', hW6⟩, -, -, hQA, -⟩
  have eσ : σ2 = σ' := (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hσ2.symm.trans happ)))).2
  rw [eσ] at hR' hS'
  rw [WP.spec_ok]
  refine ⟨rfl, hR', hS', WritesIn.trans (st := st) hw5 ⟨hW6.1, hW6.2.1, fun b hb hn => ?_⟩⟩
  rw [← eys] at hn
  exact hQA b hb ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩

/-- **The blocking send** (module docstring). -/
theorem send_ipc_block_genA (hO : SchedOpsE0A st T E R Bf SR) (hF : SchedFootE0A st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ)
    {t : U64} (ht : t ∈ T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {e : U64} (he : e ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → P1.PrioSorted (fun y => L.mem s (prioA y)) xs)
    (call : Bool) (badge : U64) (g gr d : Bool)
    (hSR4 : ∀ s4 : S, WritesIn st s s4 (EWrite T E R Bf) →
      EpStep σ (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))) →
      SR s4 (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call))))) :
    endpoint.send_ipc st ar s a true call badge g gr d t e ⦃ r => r.2 = a ∧
      sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
        ({((), blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call))}, False) ∧
      EpStateRel T E R Bf (L.mem r.1) (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      SR r.1 (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      WritesIn st s r.1 (BlkSendFpA st T Wr σ s t e) ∧
      SSzA σ (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ⦄ := by
  have hx := hR.at_ep he hk
  have hxt := hR.at_tcb ht hkt
  have hta := hP.tcb t ht
  have v1 := val_st hta; have v2 := val_blk hta; have v3 := val_badge hta; have v4 := val_flags hta
  have htq : specPtr t ∉ x.epQueue := hq e he x hk
  obtain ⟨xs, hQ, hxs, hB⟩ := hx.queue
  have hmq : ∀ y ∈ x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = prioOf σ y := by
    intro y hy
    rw [hxs] at hy
    obtain ⟨y', hy'x, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, hz, -⟩ := hR.tcb y' (hQ.mem y' hy'x)
    exact ⟨z, hz, by simp [prioOf, hz]⟩
  have happ : tcbEpAppend (Z := Unit) (specPtr t) (specPtr e) false
      (stsAct (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))) (specPtr t)) =
      ({((), blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call))}, False) :=
    blk_append_specA rfl hk hkt htq hc hmq
  have hspec : sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
      ({((), blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call))}, False) := by
    rw [sendIpc_blockA hk hc]
    unfold Fl4SpecA64.sendIpcBlocked
    rw [nd_bind_one (setThreadState_eq _ hkt)]
    exact happ
  have hz : SSzA σ (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) := by
    refine (ssz_updK_tcb σ (specPtr t) (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call))).trans
      ((ssz_stsAct _ (specPtr t)).trans fun p y n h => ?_)
    unfold blkSendA at h
    rw [updK_kheap] at h
    by_cases ep : p = specPtr e
    · subst ep; rw [Function.update_self] at h; cases h
    · rw [Function.update_of_ne ep] at h; exact ⟨y, h⟩
  have key : (do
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
      EpStateRel T E R Bf (L.mem r.1) (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      SR r.1 (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      WritesIn st s r.1 (BlkSendFpA st T Wr σ s t e) ⦄ := by
    step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
    step with obj.Tcb.set_block_obj.spec as ⟨s2, hs2⟩
    step with obj.Tcb.set_block_badge.spec as ⟨s3, hs3⟩
    simp only [lift, bind_ok]
    step with obj.Tcb.set_block_flags.spec as ⟨s4, hs4⟩
    subst hs1 hs2 hs3
    have W := block_send_writesA (E := E) (R := R) (Bf := Bf) (L := L) hP s ht e badge
      (((if g = true then endpoint.FLAG_GRANT else 0#u64) ||| (if gr = true then endpoint.FLAG_GRANT_REPLY else 0#u64))
        ||| (if call = true then endpoint.FLAG_CALL else 0#u64))
    simp only at W
    rw [← hs4] at W
    clear hs4
    obtain ⟨hA4, r1, r2, r3, r4, hW4⟩ := W
    have hS1 : EpStep σ (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))) :=
      EpStep.tcb hkt _ xt.tcbArch
    have hR1 : EpStateRel T E R Bf (L.mem s4)
        (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))) := by
      refine hR.upd_tcb hP ht _ (hA4.mono fun b hb => ?_) (Or.inl hq) ?_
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
        exact ⟨by rw [r3], by rw [r4, flags_eqA]; rfl⟩
      · intro e' r d'' h; cases h
      · intro r h; cases h
    have hSR1 := hSR4 s4 hW4 hS1
    have hnt : specPtr e ≠ specPtr t := kheap_ne hk hkt (fun _ h1 h2 => by subst h1; cases h2)
    have hk1 : (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))).kheap (specPtr e) =
        some (.endpoint x) := by rw [updK_kheap, Function.update_of_ne hnt, hk]
    have hkt1 : (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))).kheap (specPtr t) =
        some (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call))) := by rw [updK_kheap, Function.update_self]
    have htst : (L.mem s4 (stA t)).val = 4 := by rw [r1]; unfold sched.TS_BLOCKED_ON_SEND; rfl
    have hpr : ∀ y ∈ T, L.mem s4 (prioA y) = L.mem s (prioA y) := by
      intro y hy
      have hya := hP.tcb y hy
      refine hA4 _ (a_prio hya).1 ?_
      have := val_prio hya
      by_cases eyt : y = t
      · subst eyt; omega
      · have := tcb_disj hP ht hy eyt; omega
    have w04 : WritesIn st s s4 (fun b => b = stA t ∨ b = tBlockA t ∨ b = tBadgeA t ∨ b = tFlagsA t) := by
      refine ⟨hW4.1, hW4.2.1, fun b hb hn => hA4 b hb ?_⟩
      refine ⟨fun h => hn (Or.inl ?_), fun h => hn (Or.inr (Or.inl ?_)), fun h => hn (Or.inr (Or.inr (Or.inl ?_))),
        fun h => hn (Or.inr (Or.inr (Or.inr ?_)))⟩ <;> apply UScalar.eq_of_val_eq <;> omega
    refine WP.spec_mono (blkSend_tailA hO hF hP (m := L.mem s) s4 a _ _ hR1 hSR1 ht he hk1 hkt1 hc htq htst r2 hpr
      hx hsort hxs happ) ?_
    rintro r ⟨h1, h2, h3, w46⟩
    refine ⟨h1, h2, h3, (w04.trans w46).mono fun b h => ?_⟩
    rcases h with (h | h | h | h) | (h | h | ⟨w, hw, hl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (hF.back (ssz_updK_tcb σ _ _) hW4.1 h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, ?_, hl⟩)))))
      rcases List.mem_cons.1 hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr ⟨hQ.mem w hw, (hB w hw).1⟩
  refine WP.spec_mono (?_ : endpoint.send_ipc st ar s a true call badge g gr d t e ⦃ r => r.2 = a ∧
      EpStateRel T E R Bf (L.mem r.1) (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      SR r.1 (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      WritesIn st s r.1 (BlkSendFpA st T Wr σ s t e) ⦄) fun r h => ⟨h.1, hspec, h.2.1, h.2.2.1, h.2.2.2, hz⟩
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

/-- **The blocking send from `SchedSRA`** (module docstring). -/
theorem send_ipc_block_fpA (hO : SchedOpsEA st T E R Bf SR) (hF : SchedFootEA st T E R Bf SR Wr)
    (hP : EPlaced T E R Bf) (s : S) (a : A) (σ : State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt)
    {e : U64} (he : e ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs → P1.PrioSorted (fun y => L.mem s (prioA y)) xs)
    (call : Bool) (badge : U64) (g gr d : Bool) :
    endpoint.send_ipc st ar s a true call badge g gr d t e ⦃ r => r.2 = a ∧
      sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
        ({((), blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call))}, False) ∧
      EpStateRel T E R Bf (L.mem r.1) (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      SR r.1 (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      WritesIn st s r.1 (BlkSendFpA st T Wr σ s t e) ∧
      SSzA σ (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ⦄ := by
  obtain ⟨hrun, hNQ, hsane, hni⟩ := hsr
  have hq := not_queued_codeA hR ht hkt (runnable_codeA hrun)
  have hRB : RelIfBound σ (specPtr t) := hO.rd _ _ _ _ hSR hkt (Or.inl hrun)
  exact send_ipc_block_genA hO.to0 hF.to0 hP s a σ hR ht hkt hq he hk hc hsort call badge g gr d
    fun s4 hW4 hS1 => hO.block _ _ _ _ t hSR hNQ hRB hsane hni hW4 hS1 fun p x' y' h1 h2 hp => by
      rw [updK_kheap, Function.update_of_ne hp, h1] at h2
      injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩

end

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st] {Z : XSetsA} {m : McState}
  {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- **The blocking send of a timeout fault after the charge head** (module docstring): the sender `t` is the excepted
thread of `SchedSRB`; its fault is a timeout. -/
theorem send_ipc_block_tmoA (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf) (s : S) (a : A)
    (σ : State Unit) (hR : EpStateRel Z.T E R Bf (L.mem s) σ) {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t))
    (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hsr : SndRunA σ (specPtr t) xt) {b0 : Badge} (hft : xt.tcbFault = some (.timeout b0))
    {e : U64} (he : e ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x))
    (hc : CanBlockA false x)
    (hsort : ∀ xs, QueueRel (L.mem s) Z.T .Ep (qOf (L.mem s) e) xs → P1.PrioSorted (fun y => L.mem s (prioA y)) xs)
    (call : Bool) (badge : U64) (g gr d : Bool) :
    endpoint.send_ipc st ar s a true call badge g gr d t e ⦃ r => r.2 = a ∧
      sendIpc (Z := Unit) true call badge.bv g gr d (specPtr t) (specPtr e) σ =
        ({((), blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call))}, False) ∧
      EpStateRel Z.T E R Bf (L.mem r.1) (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      IpcSchedRelA st Z m κ r.1 (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ∧
      WritesIn st s r.1 (BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t e) ∧
      SSzA σ (blkSendA σ (specPtr t) (specPtr e) x xt (sndPlA badge.bv g gr call)) ⦄ := by
  obtain ⟨hrun, hNQ, -, -⟩ := hsr
  have hq := not_queued_codeA hR ht hkt (runnable_codeA hrun)
  have O : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ) := schedOpsEAOfPlacementA P
  have F : SchedFootEA st Z.T E R Bf (IpcSchedRelA st Z m κ) (fun σ s => MWrA (st := st) Z m σ s) :=
    schedFootEA_of_sched
  refine send_ipc_block_genA O.to0 F.to0 PE s a σ hR ht hkt hq he hk hc hsort call badge g gr d
    fun s4 hW4 hS1 => ?_
  have hy : (updK σ (specPtr t) (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call)))).kheap (specPtr t) =
      some (.tcb (blkTcbA xt (specPtr e) (sndPlA badge.bv g gr call))) := by
    rw [updK_kheap, Function.update_self]
  refine ⟨Z.Q, Z.R, SchedSRB.blockExA H hW4 (fun _ h => endpWriteOffRead H.toSchedSRN P h) (endpSchedStep hS1)
    hNQ (fun u x' y' h1 h2 hu => ?_) hy ?_⟩
  · rw [updK_kheap, Function.update_of_ne hu, h1] at h2
    injection h2 with h2; injection h2 with h2; subst h2; exact ⟨rfl, id⟩
  · rintro (h | ⟨_, h⟩ | ⟨_, _, -, hn⟩ | ⟨_, _, _, h⟩)
    · simp [runnable] at h
    · cases h
    · exact hn b0 hft
    · cases h

end

end

end Fl4ProofsA64.P3.Endp
