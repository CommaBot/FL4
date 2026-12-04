/-
P3 (aarch64, delete hooks W3, contract §45 step 2, executor 18): **the endpoint relation and the spec's buffer
fields across the bound-TCB unlink** (`unbind_maybe_notification`'s successor, `irqUnbindNotificationTcb_someA`).
FL4 clears the notification's `BOUND_TCB` word (off `EFoot`) and the TCB's bound-notification word; the spec clears
the two links. `NtfnTcbKeepA` does not cover it (the bound notification changes), so this is its own frame.
No named premise; new module.
-/
import Fl4ProofsA64.P3.DelNtfnEpA
import Fl4ProofsA64.P3.NtfnSendA
import Fl4ProofsA64.P3.ScRelA
import Fl4ProofsA64.P1.QueueObjs
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4SpecA64 Fl4ProofsA64.P3.Sched

/-- The bound-TCB unlink keeps every TCB's IPC buffer fields. -/
theorem unbindBound_bufA {σ : State Unit} {n t : ObjRef} {x : Notification} {y : Tcb}
    (hk : σ.kheap n = some (.notification x)) (ht : σ.kheap t = some (.tcb y)) :
    ∀ p z, σ.kheap p = some (.tcb z) → ∃ w, (updKSc (updKSc σ n (.notification { x with ntfnBoundTcb := none }))
      t (.tcb { y with tcbBoundNotification := none })).kheap p = some (.tcb w) ∧
      w.tcbIpcframe = z.tcbIpcframe ∧ w.tcbIpcBuffer = z.tcbIpcBuffer := by
  intro p z hp
  by_cases e : p = t
  · subst e
    rw [ht] at hp; cases hp
    exact ⟨{ y with tcbBoundNotification := none }, by rw [updKSc_kheap, Function.update_self], rfl, rfl⟩
  · have e' : p ≠ n := fun h => by rw [h, hk] at hp; cases hp
    exact ⟨z, by rw [updKSc_kheap, Function.update_of_ne e, updKSc_kheap, Function.update_of_ne e', hp], rfl, rfl⟩

end Fl4ProofsA64.P3

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3 Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched
open Fl4SpecA64

/-- **`EpStateRel` across the bound-TCB unlink.** -/
theorem EpStateRel.unbindBound {N T E R : Set U64} {Bf : Set (U64 × Word)} {m m' : U64 → U64}
    {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) (hP : IPlacedA N T E R Bf) {n t : U64}
    (htT : t ∈ T) {x : Notification} {y : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (ht : σ.kheap (specPtr t) = some (.tcb y))
    (hm : ∀ a, Aligned a → EFoot T E R Bf a → a ≠ tBoundA t → m' a = m a) (h0 : m' (tBoundA t) = 0#u64) :
    EpStateRel T E R Bf m' (updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none }))
      (specPtr t) (.tcb { y with tcbBoundNotification := none })) := by
  have hta := hP.e.tcb t htT
  have kh : ∀ p, p ≠ specPtr n → p ≠ specPtr t →
      (updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none }))
        (specPtr t) (.tcb { y with tcbBoundNotification := none })).kheap p = σ.kheap p := fun p h1 h2 => by
    rw [updKSc_kheap, Function.update_of_ne h2, updKSc_kheap, Function.update_of_ne h1]
  have off : ∀ a : U64, (a.val < t.val ∨ t.val + 4096 ≤ a.val) → a ≠ tBoundA t := fun a h e => by
    have := val_bound hta
    rw [← e] at this
    omega
  have inT : ∀ u ∈ T, ∀ a : U64, u.val ≤ a.val → a.val < u.val + 4096 → a.val ≠ u.val + 3368 → a ≠ tBoundA t := by
    intro u hu a h1 h2 h3
    by_cases e : u = t
    · subst e
      intro h
      rw [h, val_bound hta] at h3
      exact h3 rfl
    · have := tcb_disj hP.e htT hu e
      exact off a (by omega)
  have hl : ∀ u ∈ T, ∀ a, Aligned a → TL u a → m' a = m a := fun u hu a ha h =>
    hm a ha (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inr h⟩)))
      (inT u hu a (by unfold TL at h; omega) (by unfold TL at h; omega) (by unfold TL at h; omega))
  have hf : ∀ u ∈ T, ∀ a, Aligned a → TF u a → a.val ≠ u.val + 3368 → m' a = m a := fun u hu a ha h hne =>
    hm a ha (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl h⟩))) (inT u hu a h.1 (by have := TF.range h; omega) hne)
  have tcbR : ∀ u ∈ T, ∀ w z : Tcb, TcbRelE R m u w → z.tcbState = w.tcbState → z.tcbArch = w.tcbArch →
      z.tcbFault = w.tcbFault → z.tcbPriority = w.tcbPriority →
      z.tcbBoundNotification = optRef (m' (tBoundA u)) → TcbRelE R m' u z := by
    intro u hu w z hx es ea ef ep eb
    have hua := hP.e.tcb u hu
    have wd : ∀ a, Aligned a ∧ TF u a → a.val ≠ u.val + 3368 → m' a = m a := fun a h hne => hf u hu a h.1 h.2 hne
    have e_st : m' (stA u) = m (stA u) := wd _ (a_st hua) (by rw [val_st hua]; omega)
    have e_blk : m' (tBlockA u) = m (tBlockA u) := wd _ (a_blk hua) (by rw [val_blk hua]; omega)
    have e_badge : m' (tBadgeA u) = m (tBadgeA u) := wd _ (a_badge hua) (by rw [val_badge hua]; omega)
    have e_flags : m' (tFlagsA u) = m (tFlagsA u) := wd _ (a_flags hua) (by rw [val_flags hua]; omega)
    have e_reply : m' (tReplyA u) = m (tReplyA u) := wd _ (a_reply hua) (by rw [val_reply hua]; omega)
    have e_fault : m' (tFaultA u) = m (tFaultA u) := wd _ (a_fault hua) (by rw [val_fault hua]; omega)
    have e_prio : m' (prioA u) = m (prioA u) := wd _ (a_prio hua) (by rw [val_prio hua]; omega)
    refine ⟨by rw [e_st, es]; exact hx.st, fun e h => by rw [e_blk]; exact hx.blk e (es ▸ h),
      fun e d h => by rw [e_badge, e_flags]; exact hx.send e d (es ▸ h),
      fun e r d h => by rw [e_reply]; exact hx.recv e r d (es ▸ h),
      fun r h => by rw [e_reply]; exact hx.reply r (es ▸ h), fun r => ?_,
      by rw [e_prio, ep]; exact hx.prio, by rw [e_fault, ef]; exact hx.fault0,
      by rw [e_fault, ef]; exact hx.faultT, eb, ?_⟩
    · rw [wd _ (a_reg hua r) (by rw [regA_val hua (regIdxA_lt r)]; have := regIdxA_lt r; omega), ea]
      exact hx.regs r
    · rw [ef]
      exact hx.faultR.congr e_fault (wd _ (a_fw0 hua) (by rw [val_fw0 hua]; omega))
        (wd _ (a_fw1 hua) (by rw [val_fw1 hua]; omega)) (wd _ (a_lf hua) (by rw [val_lf hua]; omega))
        (wd _ (a_lf0 hua) (by rw [val_lf0 hua]; omega)) (wd _ (a_lf1 hua) (by rw [val_lf1 hua]; omega))
        (wd _ (a_fw2 hua) (by rw [val_fw2 hua]; omega))
  refine ⟨fun e he => ?_, fun r hr => ?_, fun u hu => ?_, fun bp hb k hk' => ?_⟩
  · obtain ⟨z, hkz, hx⟩ := hR.ep e he
    have hew : ∀ a : U64, (a.val = e.val ∨ a.val = e.val + 8) → a ≠ tBoundA t := fun a ha => by
      have := hP.e.et e he t htT
      exact off a (by omega)
    refine ⟨z, (kh _ (fun h => by rw [h, hk] at hkz; cases hkz) (fun h => by rw [h, ht] at hkz; cases hkz)).trans hkz,
      hx.frame (hm _ (a_head hP.e he).1 (a_head hP.e he).2 (hew _ (Or.inl (val_head e))))
        (hm _ (a_ts hP.e he).1 (a_ts hP.e he).2 (hew _ (Or.inr (val_ts hP.e he)))) fun u hu _ => ?_⟩
    have hua := hP.e.tcb u hu
    exact ⟨hf u hu _ (a_st hua).1 (a_st hua).2 (by rw [val_st hua]; omega),
      hf u hu _ (a_blk hua).1 (a_blk hua).2 (by rw [val_blk hua]; omega),
      hl u hu _ (a_prev hua).1 (a_prev hua).2, hl u hu _ (a_next hua).1 (a_next hua).2⟩
  · obtain ⟨z, hkz, hx⟩ := hR.reply r hr
    refine ⟨z, (kh _ (fun h => by rw [h, hk] at hkz; cases hkz) (fun h => by rw [h, ht] at hkz; cases hkz)).trans hkz,
      ?_⟩
    have := hP.e.rt r hr t htT
    rw [hx, hm _ (a_rtcb hP.e hr).1 (a_rtcb hP.e hr).2 (off _ (by rw [rTcbA_val]; omega))]
  · obtain ⟨w, hkw, hx⟩ := hR.tcb u hu
    by_cases e : u = t
    · subst e
      rw [ht] at hkw; cases hkw
      refine ⟨{ y with tcbBoundNotification := none }, by rw [updKSc_kheap, Function.update_self],
        tcbR u hu y _ hx rfl rfl rfl rfl ?_⟩
      rw [h0, optRef_zero]
    · have e1 : specPtr u ≠ specPtr t := fun h => e (specPtr_inj h)
      have e2 : specPtr u ≠ specPtr n := fun h => by rw [h, hk] at hkw; cases hkw
      have hua := hP.e.tcb u hu
      have eb : m' (tBoundA u) = m (tBoundA u) := by
        refine hm _ (a_bound hua).1 (Or.inr (Or.inr (Or.inl ⟨u, hu, Or.inl (a_bound hua).2⟩))) ?_
        have := tcb_disj hP.e htT hu e
        exact off _ (by rw [val_bound hua]; omega)
      exact ⟨w, (kh _ e2 e1).trans hkw, tcbR u hu w w hx rfl rfl rfl rfl (by rw [eb]; exact hx.bound)⟩
  · have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
    rw [hm _ (a_buf hP.e hb hk').1 (a_buf hP.e hb hk').2 (off _ (hP.e.bt _ hw t htT))]
    exact hR.buf bp hb k hk'

/-- **`EpStateRel` after FL4's two writes** of the bound-TCB unlink (the successor of
`irqUnbindNotificationTcb_someA`). -/
theorem EpStateRel.unbindBound_wr {S : Type} {st : machine.Store S} [L : LawfulStore st]
    {N T E R : Set U64} {Bf : Set (U64 × Word)} {s : S} {σ : Fl4SpecA64.State Unit}
    (hR : EpStateRel T E R Bf (L.mem s) σ) (hP : IPlacedA N T E R Bf) {n t : U64} (hn : n ∈ N) (htT : t ∈ T)
    {x : Notification} {y : Tcb}
    (hk : σ.kheap (specPtr n) = some (.notification x)) (ht : σ.kheap (specPtr t) = some (.tcb y)) :
    EpStateRel T E R Bf (L.mem (L.wr (L.wr s (ntfnBtA n) 0#u64) (boundA t) 0#u64))
      (updKSc (updKSc σ (specPtr n) (.notification { x with ntfnBoundTcb := none }))
        (specPtr t) (.tcb { y with tcbBoundNotification := none })) := by
  have hta := hP.e.tcb t htT
  have hna := hP.n.ntfn n hn
  have eb : boundA t = tBoundA t := rfl
  have aB : Aligned (boundA t) := eb ▸ (a_bound hta).1
  have h24 : (layout.ntfn.BOUND_TCB).val = 24 := by simp [layout.ntfn.BOUND_TCB]
  have vN : (ntfnBtA n).val = n.val + 24 := by
    unfold ntfnBtA
    rw [nfield_val hna (by omega), h24]
  have aN : Aligned (ntfnBtA n) := by
    unfold ntfnBtA
    exact nfield_aligned hna (by omega) (by omega)
  refine hR.unbindBound hP htT hk ht (fun a ha hf hne => ?_) ?_
  · rw [L.mem_wr_ne aB ha (fun h => hne (eb ▸ (UScalar.eq_of_val_eq h).symm)),
      L.mem_wr_ne aN ha (fun h => nw_not_efoot hP hn (by omega) (by omega) hf)]
  · rw [← eb]
    exact L.mem_wr_same aB

end Fl4ProofsA64.P3.Endp
