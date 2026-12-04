/-
P3 (aarch64, A64-P3 Stage 3, Lift 2b-1): **`handle_timeout` of the current thread after the charge head, no receiver
waiting** (kernel entry 2's `hSendO`, the blocking case): the sibling of `Stage3TimeoutSendBA.handle_timeout_recvBA`.
The timeout handler endpoint is idle or holds waiting senders; the timeout sender (excepted from
`released_ipc_queues`) blocks on it with its timeout fault, so `SchedSRA` (in `YieldQueueRelA`) holds after.

The spec's state is `blkSendA` of the faulted state; `BlkStepA` (`blkSendA_step`) gives the consumers their spec-side
facts (`SIKA`, `SpecSchedA`, `SchedValidA`, `QBlkA`).

No named premise but `hconv`, `hmax` ([P], as `handle_timeout_recvBA`). New module.
-/
import Fl4ProofsA64.P3.Stage3SendBlkSpecA
import Fl4ProofsA64.P3.Stage3TimeoutSendBA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64
  Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

set_option maxHeartbeats 2000000 in
/-- **`handle_timeout` with no receiver waiting** (module docstring). -/
theorem handle_timeout_blockBA {s : S} {σ : State Unit} (a : A)
    (P : IpcSchedPlacementA Z.th N E R Bf) (PE : EPlaced Z.T E R Bf)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv) (hconv : Fl4TicksToUsLegacyAgree)
    {t : U64} (H : SchedSRB st Z m κ s σ (specPtr t)) (hM : McpRelA Z.T m (L.mem s) σ)
    (hY : YieldRelA Z.T Z.C m (L.mem s) σ)
    (ht : t ∈ Z.T) {xt : Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt))
    (hRun : SndRunA σ (specPtr t) xt)
    {slot ep hb : U64} {sd rv g gr : Bool}
    (hslot : obj.Tcb.slot t layout.tcb.SLOT_TIMEOUT_HANDLER = ok slot)
    (hcap : obj.Slot.cap st slot s = ok (.Endpoint ep hb sd rv g gr))
    (hgc : getCap (Z := Unit) (getTcbTimeoutHandlerPtr (specPtr t)) σ =
      ({(.endpointCap (specPtr ep) hb.bv (rightsOfA sd rv g gr), σ)}, False))
    (he : ep ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr ep) = some (.endpoint x)) (hc : CanBlockA false x)
    (hs : PrioSortedA σ x.epQueue) (badge : U64) :
    faults.handle_timeout st ar s a t (.Timeout badge) ⦃ r => r.2 = a ∧
      let x1 : Tcb := { xt with tcbFault := some (.timeout badge.bv) }
      let σ1 := updK σ (specPtr t) (.tcb x1)
      let τ := blkSendA σ1 (specPtr t) (specPtr ep) x x1 (sndPlA hb.bv g gr false)
      fl4HandleTimeout (Z := Unit) (specPtr t) (.timeout badge.bv) σ = ({((), τ)}, False) ∧
      sendIpc (Z := Unit) true false hb.bv g gr false (specPtr t) (specPtr ep) σ1 = ({((), τ)}, False) ∧
      BlkStepA σ1 τ (specPtr t) (specPtr ep) x x1 (sndPlA hb.bv g gr false) ∧
      (∃ Q' R', YieldQueueRelA (st := st) { Z with Q := Q', R := R' } m κ r.1 τ) ∧
      EpStateRel Z.T E R Bf (L.mem r.1) τ ∧
      WritesIn st s r.1 (fun b => FaultWA t b ∨
        BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b) ∧
      SSzA σ τ ⦄ := by
  have hta := PE.tcb t ht
  have w1 := faultWords_wrA (st := st) PE.tcb ht s badge
  let x1 : Tcb := { xt with tcbFault := some (.timeout badge.bv) }
  let σ1 := updK σ (specPtr t) (.tcb x1)
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3376 ∧ K.val ≠ 3384 ∧ K.val ≠ 3392 ∧ K.val ≠ 3400) →
      L.mem (timeoutFaultWordsA st s t badge) (wa u K) = L.mem s (wa u K) :=
    fun u hu K h1 h2 h3 => w1.mem_eq (field_aligned (PE.tcb u hu) h1 h2) (not_faultWA hta (PE.tcb u hu) h1 h3)
  have far : ∀ p, p ≠ specPtr t → σ1.kheap p = σ.kheap p := fun p hp => by simp [σ1, hp]
  have hkt1 : σ1.kheap (specPtr t) = some (.tcb x1) := by simp [σ1]
  have hne : specPtr ep ≠ specPtr t := fun e => by rw [e, hkt] at hk; cases hk
  have H1 : SchedSRB st Z m κ (timeoutFaultWordsA st s t badge) σ1 (specPtr t) := SchedSRB.faultTmoA H ht hkt badge _
  have HE1 : EpStateRel Z.T E R Bf (L.mem (timeoutFaultWordsA st s t badge)) σ1 := EpStateRel.faultTmoA HE PE ht hkt badge
  have hk1 : σ1.kheap (specPtr ep) = some (.endpoint x) := by rw [far _ hne]; exact hk
  have hz1 : SSzA σ σ1 := ssz_updK_tcb σ _ _
  have hmq : ∀ a ∈ x.epQueue, ∃ y, σ.kheap a = some (.tcb y) := by
    intro a ha
    obtain ⟨xs, hQ, hxs, -⟩ := (HE.at_ep he hk).queue
    rw [hxs] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, -⟩ := HE.tcb u (hQ.mem u hu)
    exact ⟨y, hy⟩
  have hs1 : PrioSortedA σ1 x.epQueue := by
    refine hs.imp_of_mem fun {a b} _ _ hab ya yb ha hb => ?_
    have back : ∀ c y, σ1.kheap c = some (.tcb y) → ∃ y0, σ.kheap c = some (.tcb y0) ∧
        y.tcbPriority = y0.tcbPriority := fun c y hc => by
      by_cases e : c = specPtr t
      · rw [e, hkt1] at hc; cases hc; exact ⟨xt, by rw [e]; exact hkt, rfl⟩
      · exact ⟨y, by rw [← far c e]; exact hc, rfl⟩
    obtain ⟨ya0, ha0, ea⟩ := back a ya ha
    obtain ⟨yb0, hb0, eb⟩ := back b yb hb
    rw [ea, eb]
    exact hab ya0 yb0 ha0 hb0
  have hsort := prioSorted_of_specA PE.tcb HE1 (HE1.at_ep he hk1) hs1
  have hte : specPtr t ≠ specPtr ep := fun e => hne e.symm
  have B : BlkStepA σ1 (blkSendA σ1 (specPtr t) (specPtr ep) x x1 (sndPlA hb.bv g gr false)) (specPtr t)
      (specPtr ep) x x1 (sndPlA hb.bv g gr false) := blkSendA_step hte
  -- the program
  unfold faults.handle_timeout faults.send_fault_ipc
  simp only [hslot, bind_ok, hcap, setTimeoutFault_exactA, uncurry_apply_pair, Std.bind_assoc]
  refine WP.spec_bind (send_ipc_block_tmoA (ar := ar) P PE _ a σ1 HE1 H1 ht hkt1
    (show SndRunA σ1 (specPtr t) x1 from hRun) (b0 := badge.bv) rfl he hk1 hc hsort false hb g gr false) ?_
  rintro ⟨s', a'⟩ ⟨ha, hsp, HE', ⟨Q', R', H'⟩, hw, hz⟩
  simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
  generalize hτ : blkSendA σ1 (specPtr t) (specPtr ep) x x1 (sndPlA hb.bv g gr false) = τ at B hsp HE' H' hz
  have wall : WritesIn st s s' (fun b => FaultWA t b ∨
      BlkSendFpA st Z.T (fun σ s => MWrA (st := st) Z m σ s) σ s t ep b) := by
    refine (w1.trans hw).mono fun b h => h.imp id fun h => ?_
    rcases h with h | h | h | h | h | ⟨v, hv, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, ?_, h⟩)))))
      exact hv.imp id fun hv => ⟨hv.1, (tw v hv.1 3336#u64 (by simp) (by simp) (by simp)).symm.trans hv.2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mwr_back rfl rfl hz1 w1.1 h))))))
  have K : SIKA (specPtr ep) (fun o => o = specPtr t) (fun _ => False) false σ1 τ := B.sika hkt1 hk1 rfl
  have KI := K.ipcKeep
  have htcb : ∀ u ∈ Z.T, ∀ y, σ.kheap (specPtr u) = some (.tcb y) →
      ∃ y', τ.kheap (specPtr u) = some (.tcb y') ∧ y'.tcbMcpriority = y.tcbMcpriority ∧
        y'.tcbYieldTo = y.tcbYieldTo ∧ y'.tcbFlags = y.tcbFlags := by
    intro u _ y hy
    by_cases e : specPtr u = specPtr t
    · rw [e, hkt] at hy
      cases hy
      obtain ⟨y', hy', -, -, -, m2, y2, f2⟩ := KI.tcb _ _ hkt1
      exact ⟨y', by rw [e]; exact hy', m2, y2, f2⟩
    · obtain ⟨y', hy', -, -, -, m2, y2, f2⟩ := KI.tcb _ _ (show σ1.kheap (specPtr u) = some (.tcb y) by
        rw [far _ e]; exact hy)
      exact ⟨y', hy', m2, y2, f2⟩
  have hscY : ∀ c ∈ Z.C, ∃ y n y', σ.kheap (scNameA m c) = some (.schedContext y n) ∧
      τ.kheap (scNameA m c) = some (.schedContext y' n) ∧ y'.scYieldFrom = y.scYieldFrom := by
    intro c hc'
    obtain ⟨y0, n0, hy0, -⟩ := H.scr.sc c hc'
    have hne' : scNameA m c ≠ specPtr t := fun e => by rw [e, hkt] at hy0; cases hy0
    obtain ⟨y', hy', hs'⟩ := K.scF (show σ1.kheap (scNameA m c) = some (.schedContext y0 n0) by
      rw [far _ hne']; exact hy0)
    exact ⟨y0, n0, y', hy0, hy', hs'.yf⟩
  have wk : ∀ u ∈ Z.T, ∀ K : U64, (K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3456#u64) → L.mem s' (wa u K) = L.mem s (wa u K) := by
    intro u hu K hK
    have hua := PE.tcb u hu
    have hK1 : K.val < 4096 := by rcases hK with rfl | rfl | rfl <;> simp
    refine wall.mem_eq (field_aligned hua hK1 (by rcases hK with rfl | rfl | rfl <;> simp)) ?_
    rintro (c | c)
    · exact not_faultWA hta hua hK1 (by rcases hK with rfl | rfl | rfl <;> simp) c
    have notE : ¬ EWrite Z.T E R Bf (wa u K) := not_ew_offA PE hu hK1
      (by rcases hK with rfl | rfl | rfl <;> (unfold TWOffN; simp))
      (by rcases hK with rfl | rfl | rfl <;> simp) (by rcases hK with rfl | rfl | rfl <;> simp)
    have tf : ∀ (b : U64) (k : Nat), wa u K = b → b.val = t.val + k → TWOffN k → False := fun b k e hv hk' =>
      notE (e ▸ Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl (twf_ofA k hv hk')⟩)))
    rcases c with c | c | c | c | c | ⟨v, hv, c⟩ | c
    · exact tf _ 3328 c (Endp.val_st hta) (by unfold TWOffN; omega)
    · exact tf _ 3336 c (Endp.val_blk hta) (by unfold TWOffN; omega)
    · exact tf _ 3344 c (Endp.val_badge hta) (by unfold TWOffN; omega)
    · exact tf _ 3352 c (Endp.val_flags hta) (by unfold TWOffN; omega)
    · exact notE (Or.inl ⟨ep, he, c⟩)
    · have hvT : v ∈ Z.T := by
        rcases hv with rfl | hv
        · exact ht
        · exact hv.1
      exact notE (Or.inr (Or.inr (Or.inl ⟨v, hvT, Or.inr c⟩)))
    · rcases hK with rfl | rfl | rfl
      · exact yieldTcbNotMWrA H.toSchedSRN hu (by simp) c
      · exact yieldTcbNotMWrA H.toSchedSRN hu (by simp) c
      · exact yieldFlagsNotMWrA H.toSchedSRN hu c
  obtain ⟨Mc, Yl⟩ := yieldFrameA hM hY (fun u hu => ⟨wk u hu _ (Or.inl rfl), wk u hu _ (Or.inr (Or.inr rfl))⟩)
    (fun u hu => wk u hu _ (Or.inr (Or.inl rfl)))
    htcb hscY
  have hcapT : fl4MaxConsumedTicks = maxTicksToUs :=
    (show fl4MaxConsumedTicks = core.num.U64.MAX.bv from rfl).trans hmax.symm
  exact ⟨ha, fl4HandleTimeout_sendA hcapT hconv hkt hgc hsp,
    hsp, B, ⟨Q', R', H', fun u hu y hy => (HE'.at_tcb hu hy).st, Mc, Yl⟩, HE', wall, hz1.trans hz⟩

end

end

end Fl4ProofsA64.P3
