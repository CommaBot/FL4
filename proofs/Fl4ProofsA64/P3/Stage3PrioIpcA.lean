/-
P3 (aarch64, A64-P3 Stage 3, Lift 3e): **the IPC relations across SetPriority's priority write and `reorder_ep`**
(x86 `P3/IpcSetPrio`'s `TcbRelE.prio_wr`, `ntfn_upd_prio`, `reorderEp_eq`, `ep_reorder_rel`, ported).

* `TcbRelE.prio_wrA`, **`EpStateRel.prioWrA`**, **`NtfnStateRel.prioWrA`**: the relations after FL4's `PRIO` word
  write and the spec's `tcbPriority` update.
* `reorderEp_eqA`: the spec's `reorder_ep` of a queued thread.
* **`ep_reorder_relA`**: FL4's `reorder_ep` refines it, the queue without `t` priority-sorted (`hsort`), one
  `SchedOpsEA.stable` step.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3PrioReorderA
import Fl4ProofsA64.P3.EpSendBlkA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- A TCB's endpoint relation across a write of its priority word (x86 `TcbRelE.prio_wr`). -/
theorem TcbRelE.prio_wrA {m m' : U64 → U64} {t : U64} {x : Fl4SpecA64.Tcb} (ht : TcbAddr t) (h : TcbRelE R m t x)
    (hA : ∀ b, Aligned b → b.val ≠ t.val + 3448 → m' b = m b) (pr : Fl4SpecA64.Priority)
    (hp : (m' (prioA t)).val = pr.toNat) : TcbRelE R m' t { x with tcbPriority := pr } := by
  have g : ∀ {b : U64}, Aligned b → b.val ≠ t.val + 3448 → m' b = m b := fun hb hv => hA _ hb hv
  refine ⟨?_, fun e he => ?_, fun e d hs => ?_, fun e r d hs => ?_, fun r hs => ?_, fun r => ?_, hp, ?_, ?_, ?_, ?_⟩
  · rw [g (a_st ht).1 (by rw [val_st ht]; omega)]; exact h.st
  · rw [g (a_blk ht).1 (by rw [val_blk ht]; omega)]; exact h.blk e he
  · rw [g (a_badge ht).1 (by rw [val_badge ht]; omega), g (a_flags ht).1 (by rw [val_flags ht]; omega)]
    exact h.send e d hs
  · rw [g (a_reply ht).1 (by rw [val_reply ht]; omega)]; exact h.recv e r d hs
  · rw [g (a_reply ht).1 (by rw [val_reply ht]; omega)]; exact h.reply r hs
  · rw [g (a_reg ht r).1 (by rw [regA_val ht (regIdxA_lt r)]; have := regIdxA_lt r; omega)]; exact h.regs r
  · rw [g (a_fault ht).1 (by rw [val_fault ht]; omega)]; exact h.fault0
  · rw [g (a_fault ht).1 (by rw [val_fault ht]; omega)]; exact h.faultT
  · rw [g (a_bound ht).1 (by rw [val_bound ht]; omega)]; exact h.bound
  · exact h.faultR.congr' ht (fun v => v ≠ t.val + 3448) hA fun k h1 h2 => by omega

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **`EpStateRel` across a priority write** (module docstring). -/
theorem EpStateRel.prioWrA {s : S} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf (L.mem s) σ)
    (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {v : U64} (hv : v.val < 256) :
    EpStateRel T E R Bf (L.mem (L.wr s (prioA t) v))
      (updKSc σ (specPtr t) (.tcb { x with tcbPriority := BitVec.ofNat 8 v.val })) := by
  have hta := hP.tcb t ht
  have aP := (a_prio hta).1
  have vP := val_prio hta
  have off : ∀ b, Aligned b → b.val ≠ t.val + 3448 → L.mem (L.wr s (prioA t) v) b = L.mem s b :=
    fun b hb h => mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  exact hR.upd_tcb hP ht _ (fun b hb ⟨_, hn⟩ => off b hb (fun e => hn (TF.of_val (a_prio hta).2 (by rw [vP]; exact e))))
    (Or.inr ⟨off _ (a_st hta).1 (by rw [val_st hta]; omega), off _ (a_blk hta).1 (by rw [val_blk hta]; omega)⟩)
    (TcbRelE.prio_wrA hta (hR.at_tcb ht hk) off _ (by
      rw [L.mem_wr_same aP]; simp only [BitVec.toNat_ofNat]; omega))

/-- **`NtfnStateRel` across a priority write** (module docstring). -/
theorem NtfnStateRel.prioWrA {N : Set U64} {s : S} {σ : Fl4SpecA64.State Unit} (hR : NtfnStateRel N T (L.mem s) σ)
    (hPN : NPlaced T N) (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {v : U64} (hv : v.val < 256) :
    NtfnStateRel N T (L.mem (L.wr s (prioA t) v))
      (updKSc σ (specPtr t) (.tcb { x with tcbPriority := BitVec.ofNat 8 v.val })) := by
  have hta := hP.tcb t ht
  have aP := (a_prio hta).1
  have vP := val_prio hta
  have off : ∀ b, Aligned b → b.val ≠ t.val + 3448 → L.mem (L.wr s (prioA t) v) b = L.mem s b :=
    fun b hb h => mem_wr_ne' aP hb (fun e => h (by rw [← e]; exact vP))
  have nw : ∀ n ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 →
      L.mem (L.wr s (prioA t) v) (wa n K) = L.mem s (wa n K) := fun n hn K h1 h2 =>
    off _ (nword hPN hn h1 h2).1 (by
      rw [nfield_val (hPN.ntfn n hn) (by omega)]
      have := hPN.disj n hn t ht
      omega)
  have tw : ∀ y ∈ T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → (y ≠ t ∨ K.val ≠ 3448) →
      L.mem (L.wr s (prioA t) v) (wa y K) = L.mem s (wa y K) := fun y hy K h1 h2 h3 => by
    have hya := hP.tcb y hy
    refine off _ (field_aligned hya h1 h2) ?_
    rw [Notif.tfield_val hya h1]
    by_cases e : y = t
    · subst e
      rcases h3 with h3 | h3
      · exact absurd rfl h3
      · omega
    · have := tcb_disj hP ht hy e
      omega
  have tl : ∀ y ∈ T, TLinksEq (L.mem s) (L.mem (L.wr s (prioA t) v)) y := fun y hy =>
    ⟨by rw [prevEp_eq]; exact tw y hy _ (by simp) (by simp) (Or.inr (by simp)),
      by rw [nextEp_eq]; exact tw y hy _ (by simp) (by simp) (Or.inr (by simp))⟩
  have h1 := hR.at_tcb ht hk
  refine hR.upd_tcb ht _ (fun n hn => ⟨?_, ?_, ?_, ?_, ?_⟩) (fun y hy e => ⟨?_, ?_, ?_, ?_⟩) tl
    (Or.inr ⟨by rw [stA_eq]; exact tw t ht _ (by simp) (by simp) (Or.inr (by simp)),
      by rw [tBlockA_eq]; exact tw t ht _ (by simp) (by simp) (Or.inr (by simp))⟩) ⟨?_, ?_, ?_, ?_⟩
  · rw [Notif.epHeadA_eq]; exact nw n hn _ (by simp) (by simp)
  · rw [Notif.epTSA_eq]; exact nw n hn _ (by simp) (by simp)
  · rw [Notif.nBadgeA_eq]; exact nw n hn _ (by simp) (by simp)
  · rw [Notif.nBoundA_eq]; exact nw n hn _ (by simp) (by simp)
  · rw [Notif.nScA_eq]; exact nw n hn _ (by simp) (by simp)
  · rw [stA_eq]; exact tw y hy _ (by simp) (by simp) (Or.inl e)
  · rw [tBlockA_eq]; exact tw y hy _ (by simp) (by simp) (Or.inl e)
  · rw [badgeRegA_eq]; exact tw y hy _ (by simp) (by simp) (Or.inl e)
  · rw [prioA_eq']; exact tw y hy _ (by simp) (by simp) (Or.inl e)
  · rw [stA_eq, tw t ht _ (by simp) (by simp) (Or.inr (by simp)), ← stA_eq]; exact h1.st
  · intro n hn
    rw [tBlockA_eq, tw t ht _ (by simp) (by simp) (Or.inr (by simp)), ← tBlockA_eq]; exact h1.blk n hn
  · rw [badgeRegA_eq, tw t ht _ (by simp) (by simp) (Or.inr (by simp)), ← badgeRegA_eq]; exact h1.badge
  · show (L.mem (L.wr s (prioA t) v) (prioA t)).val = (BitVec.ofNat 8 v.val).toNat
    rw [L.mem_wr_same aP]; simp only [BitVec.toNat_ofNat]; omega

end

section Spec
open Fl4SpecA64 Fl4Spec

theorem assert_trueA {σ' : Type} {P : Prop} (h : P) (s : σ') : NonDet.assert P s = ({((), s)}, False) := by
  simp [NonDet.assert, h]

/-- The spec's `reorder_ep` of a queued thread (x86 `reorderEp_eq`). -/
theorem reorderEp_eqA {σ : State Unit} {e t : ObjRef} {x : Endpoint} {xt : Tcb}
    (hk : σ.kheap e = some (.endpoint x)) (hkt : σ.kheap t = some (.tcb xt)) (htq : t ∈ x.epQueue)
    (g : ObjRef → Priority)
    (hq : ∀ y ∈ removeAll t x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧ z.tcbPriority = g y) :
    reorderEp (Z := Unit) e t σ = ({((), updK σ e (.endpoint (updateEpQueue x
      (specIns (removeAll t x.epQueue) g xt.tcbPriority t) true)))}, False) := by
  have hne : x.epQueue ≠ [] := List.ne_nil_of_mem htq
  have hni : x ≠ .idleEP := by rintro rfl; exact hne rfl
  unfold reorderEp
  rw [nd_bind_one (getEndpoint_eq hk), nd_bind_one (assert_trueA hni σ), nd_pure_bind',
    nd_bind_one (assert_trueA hne σ), nd_pure_bind', nd_bind_one (tcbAppend_eq hkt _ g hq)]
  exact setEndpoint_eq _ hk

end Spec

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {SR : S → Fl4SpecA64.State Unit → Prop}

set_option maxHeartbeats 4000000 in
/-- **`reorder_ep` refines `reorder_ep`** for a thread queued on the endpoint, the rest of the queue sorted by
priority (x86 `ep_reorder_rel`). -/
theorem ep_reorder_relA (hO : SchedOpsE0A st T E R Bf SR) (hP : EPlaced T E R Bf) (s : S)
    (σ : Fl4SpecA64.State Unit) (hR : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {xt : Fl4SpecA64.Tcb} (hkt : σ.kheap (specPtr t) = some (.tcb xt)) {e : U64} (he : e ∈ E)
    {x : Fl4SpecA64.Endpoint} (hk : σ.kheap (specPtr e) = some (.endpoint x)) (htq : specPtr t ∈ x.epQueue)
    (hsort : ∀ xs, QueueRel (L.mem s) T .Ep (qOf (L.mem s) e) xs →
      PrioSorted (fun y => L.mem s (prioA y)) (xs.erase t)) :
    endpoint.reorder_ep st s e t ⦃ s' =>
      ∃ σ', Fl4SpecA64.reorderEp (Z := Unit) (specPtr e) (specPtr t) σ = ({((), σ')}, False) ∧
        EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ∧ WritesIn st s s' (EWrite T E R Bf) ∧
        (∃ y, σ' = updK σ (specPtr e) (.endpoint y) ∧ ∀ u, u ∈ y.epQueue ↔ u ∈ x.epQueue) ∧
        σ' = updK σ (specPtr e) (.endpoint (Fl4SpecA64.updateEpQueue x
          (specIns (Fl4SpecA64.removeAll (specPtr t) x.epQueue) (prioOf σ) xt.tcbPriority (specPtr t))
          true)) ∧
        ∃ W : List U64, (∀ w ∈ W, w ∈ T ∧ specPtr w ∈ x.epQueue) ∧ QAgree T e W (L.mem s) (L.mem s') ⦄ := by
  have hx := hR.at_ep he hk
  have hxt := hR.at_tcb ht hkt
  obtain ⟨xs, hQ, hxs, hB⟩ := hx.queue
  have htxs : t ∈ xs := by
    rw [hxs] at htq; obtain ⟨y, hy, ey⟩ := List.mem_map.1 htq; rw [← specPtr_inj ey]; exact hy
  have hnd := hQ.nodup
  have hsorted := hsort xs hQ
  refine WP.spec_mono (ep_reorder_fullA hP s he t xs hQ htxs) ?_
  rintro s' ⟨hA1, hA2, hA3, hA4⟩
  set ys := insPrio (fun y => L.mem s (prioA y)) (L.mem s (prioA t)) t (xs.erase t) with hys
  have hrm : Fl4SpecA64.removeAll (specPtr t) x.epQueue = (xs.erase t).map specPtr := by
    rw [hxs]; exact removeAll_map hnd t
  have hq : ∀ y ∈ Fl4SpecA64.removeAll (specPtr t) x.epQueue, ∃ z, σ.kheap y = some (.tcb z) ∧
      z.tcbPriority = prioOf σ y := by
    intro y hy
    rw [hrm] at hy
    obtain ⟨y', hy'x, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, hz, -⟩ := hR.tcb y' (hQ.mem y' (List.mem_of_mem_erase hy'x))
    exact ⟨z, hz, by simp [prioOf, hz]⟩
  have hlist : specIns (Fl4SpecA64.removeAll (specPtr t) x.epQueue) (prioOf σ) xt.tcbPriority (specPtr t) =
      ys.map specPtr := by
    rw [hrm]
    exact specIns_map hsorted hxt.prio fun y hy => by
      obtain ⟨z, hz, hzr⟩ := hR.tcb y (hQ.mem y (List.mem_of_mem_erase hy))
      exact ⟨z, hz, hzr.prio⟩
  have hmem : ∀ y ∈ ys, y ∈ xs := fun y hy => by
    rcases mem_insPrio_sorted hsorted hy with rfl | hy'
    · exact htxs
    · exact List.mem_of_mem_erase hy'
  have hmem' : ∀ y ∈ xs, y ∈ ys := fun y hy => by
    rw [hys, insPrio_eq_sorted _ _ t _ hsorted, List.mem_append, List.mem_cons]
    by_cases e : y = t
    · exact Or.inr (Or.inl e)
    · have h' := (List.mem_erase_of_ne e).2 hy
      rw [← List.takeWhile_append_dropWhile (l := xs.erase t) (p := fun y => !decide (L.mem s (prioA t) > L.mem s (prioA y))),
        List.mem_append] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  refine ⟨_, by rw [reorderEp_eqA hk hkt htq (prioOf σ) hq, hlist], ?_,
    hO.stable _ _ _ _ hSR hA4 (EpStep.ep hk) (NoBlockE.updO _ _ fun _ h => by cases h), hA4, ⟨_, rfl, fun u => ?_⟩,
    by rw [hlist], xs, fun w hw => ⟨hQ.mem w hw, by rw [hxs]; exact List.mem_map_of_mem hw⟩, hA3⟩
  · refine hR.upd_ep hP he _ (hA3.mono fun b ⟨_, h2, h3⟩ => ⟨h2, fun ⟨w, hw, hl⟩ => h3 ⟨w, hQ.mem w hw,
      (hB w hw).1, hl⟩⟩) ?_
    have hne : ys ≠ [] := insPrio_ne_nil hsorted
    have hkeep : ∀ y ∈ ys, L.mem s' (stA y) = L.mem s (stA y) ∧ L.mem s' (tBlockA y) = L.mem s (tBlockA y) := by
      intro y hy
      have hyT := hQ.mem y (hmem y hy)
      have hya := hP.tcb y hyT
      have g : ∀ a : U64, Aligned a → TF y a → L.mem s' a = L.mem s a := by
        intro a ha hf
        refine hA3 a ha ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
        · have := hP.et e he y hyT; unfold EW at hw; have := hf.range; omega
        · by_cases ew : w = y
          · subst ew; exact hl.not_tf hf
          · have := tcb_disj hP (hQ.mem w hw) hyT (Ne.symm ew); unfold TL at hl; have := hf.range; omega
      exact ⟨g _ (a_st hya).1 (a_st hya).2, g _ (a_blk hya).1 (a_blk hya).2⟩
    cases x with
    | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at htq
    | sendEP q =>
      obtain ⟨h1, xs0, -, hq0, -, h4⟩ := hx
      have hxs0 : xs0 = xs := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (hq0.symm.trans hxs)
      subst hxs0
      refine ⟨by rw [hA2]; exact h1, ys, hne, rfl, hA1, fun y hy => ?_⟩
      obtain ⟨k1, k2⟩ := hkeep y hy
      obtain ⟨q1, q2⟩ := h4 y (hmem y hy)
      exact ⟨by rw [k1]; exact q1, by rw [k2]; exact q2⟩
    | recvEP q =>
      obtain ⟨h1, xs0, -, hq0, -, h4⟩ := hx
      have hxs0 : xs0 = xs := List.map_injective_iff.2 (fun a b h => specPtr_inj h) (hq0.symm.trans hxs)
      subst hxs0
      refine ⟨by rw [hA2]; exact h1, ys, hne, rfl, hA1, fun y hy => ?_⟩
      obtain ⟨k1, k2⟩ := hkeep y hy
      obtain ⟨q1, q2⟩ := h4 y (hmem y hy)
      exact ⟨by rw [k1]; exact q1, by rw [k2]; exact q2⟩
  · cases x with
    | idleEP => simp [Fl4SpecA64.Endpoint.epQueue] at htq
    | sendEP q =>
      simp only [Fl4SpecA64.updateEpQueue, Fl4SpecA64.Endpoint.epQueue] at hxs ⊢
      rw [hxs, List.mem_map, List.mem_map]
      exact ⟨fun ⟨a, ha, e⟩ => ⟨a, hmem a ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, hmem' a ha, e⟩⟩
    | recvEP q =>
      simp only [Fl4SpecA64.updateEpQueue, Fl4SpecA64.Endpoint.epQueue] at hxs ⊢
      rw [hxs, List.mem_map, List.mem_map]
      exact ⟨fun ⟨a, ha, e⟩ => ⟨a, hmem a ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, hmem' a ha, e⟩⟩

end

end

end

end Fl4ProofsA64.P3.Endp
