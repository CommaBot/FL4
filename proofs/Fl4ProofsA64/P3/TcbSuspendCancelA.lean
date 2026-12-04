/-
P3 (AArch64): the cancellation prefix of `sched.suspend` (every IPC state), and the frames the
rest of the composition needs.

* **`suspendCancelA`**: `ipc.cancel_ipc` refines l4v `cancel_ipc` in every thread state: the
  `BlockedOnReply` arm is `cancel_ipc_replyA`, the others `cancel_ipc_rel`, `cancel_ipc_footA`
  and `cancelIpc_keepA`. Result `SuspendCancelPostA`.
* **`suspendOffTcbA`**: the writes of the cancellation miss the TCBs' MCP, yield-target and
  affinity words; **`replyBlockOffMWrA`**: the scheduler's writes miss every reply word.

Premises on the caller side: the object the thread is blocked on is tracked and holds it
(endpoint / notification), a receiver's reply points back (`RepOKA`), the reply of a
`BlockedOnReply` thread is tracked, points back and its SCs are covered.

No named premise.
-/
import Fl4ProofsA64.P3.CancelIpcReplyA
import Fl4ProofsA64.P3.CancelIpcKeepA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif Fl4SpecA64 Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
variable {Z : XSetsA} {m : McState} {κ : U64 → U64} {N E R : Set U64} {Bf : Set (U64 × Word)}

/-- A reply object's words are outside the scheduler write footprint. -/
theorem replyBlockOffMWrA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (P : IpcSchedPlacementA Z.th N E R Bf) {r b : U64} (hr : r ∈ R) (hlo : r.val ≤ b.val)
    (hhi : b.val < r.val + 32) : ¬ MWrA (st := st) Z m σ s b := by
  have hp := P.reply r hr
  have hK : b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
    have h := H.place.ks r _ hp (fun irq => by
      have := H.place.irqK hp irq
      cases this)
    change r.val + 32 ≤ (L.ksb s).val ∨ _ at h
    omega
  have hS : ¬ ScFootA Z.C m σ b := by
    intro h
    have hd := H.scp.th_out h hp
    change b.val < r.val ∨ r.val + 32 ≤ b.val at hd
    omega
  refine H.not_mwr hS (fun t ht => ?_) hK
  have hty := (H.thT t).2 ht
  have hne : r ≠ t := by
    rintro rfl
    rw [hty] at hp
    cases hp
  have h := H.place.apart r t (.other 32) .tcb hp hty hne
  change r.val + 32 ≤ t.val ∨ t.val + 4096 ≤ r.val at h
  omega

/-- The cancellation misses the TCBs' MCP, yield-target and affinity words. -/
theorem suspendOffTcbNatA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (hP : IPlacedA N Z.T E R Bf) {u K : U64} (hu : u ∈ Z.T)
    (hKv : K.val = 3440 ∨ K.val = 3472 ∨ K.val = 3520 ∨ K.val = 3456) :
    ¬ CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) (wa u K) := by
  have PE := hP.e
  have hua := H.core.tcbs u hu
  have hv : (wa u K).val = u.val + K.val := Notif.tfield_val hua (by omega)
  have hty := (H.thT u).2 hu
  -- a word of a TCB of `T` at one of these offsets
  have tcb_off : ∀ t ∈ Z.T, ∀ k : Nat, k < 4096 → (wa u K).val = t.val + k → k = K.val := by
    intro t ht k hk e
    rw [hv] at e
    by_cases htu : t = u
    · subst t; omega
    · have h := H.place.apart t u .tcb .tcb ((H.thT t).2 ht) hty htu
      change t.val + 4096 ≤ u.val ∨ u.val + 4096 ≤ t.val at h
      omega
  have hin : u.val ≤ (wa u K).val ∧ (wa u K).val < u.val + 4096 := by omega
  rintro ((h | h | h) | ⟨q, hq, h⟩ | ⟨sc, hc, h⟩)
  · rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨t, ht, h | h⟩ | h
    · have := PE.et e he u hu; omega
    · have := PE.rt r hr u hu; omega
    · obtain ⟨h1, h2⟩ := h
      have hk := tcb_off t ht ((wa u K).val - t.val) (by unfold TWOffN at h2; omega) (by omega)
      rw [hk] at h2
      unfold TWOffN at h2
      omega
    · rcases h with h | h
      · have := tcb_off t ht 3496 (by omega) h; omega
      · have := tcb_off t ht 3504 (by omega) h; omega
    · have := PE.bt _ h u hu; omega
  · rcases h with ⟨n, hn, h1, h2⟩ | ⟨t, ht, h⟩
    · have hpn : Z.th n = some (.other 64) → False := fun hp => by
        have hne : n ≠ u := by
          rintro rfl
          rw [hty] at hp
          cases hp
        have h := H.place.apart n u (.other 64) .tcb hp hty hne
        change n.val + 64 ≤ u.val ∨ u.val + 4096 ≤ n.val at h
        omega
      have := hP.n.disj n hn u hu; omega
    · have hta := PE.tcb t ht
      have hval : (wa u K).val = t.val + 3328 ∨ (wa u K).val = t.val + 3336 ∨ (wa u K).val = t.val + 256 ∨
          (wa u K).val = t.val + 3496 ∨ (wa u K).val = t.val + 3504 ∨ (wa u K).val = t.val + 3376 := by
        rcases h with h | h | h | h | h | h <;>
          rw [h] <;>
          (try simp only [stA_eq, Notif.tBlockA_eq, Notif.badgeRegA_eq, Notif.nextEp_eq, Notif.prevEp_eq]) <;>
          rw [Notif.tfield_val hta] <;> simp
      rcases hval with h | h | h | h | h | h <;>
        · have := tcb_off t ht _ (by omega) h; omega
  · have e : wa u K = L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION := h
    have hK' : (wa u K).val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ (wa u K).val := by
      have h := H.place.ks u _ hty (fun irq => by
        have := H.place.irqK hty irq
        cases this)
      change u.val + 4096 ≤ (L.ksb s).val ∨ _ at h
      omega
    have hn := H.node_in H.sch.cpuCs (o := layout.node.SCHED_ACTION) (by simp [layout.node.SCHED_ACTION])
    rw [e] at hK'
    omega
  · have PEq := replyNextPlaceA (Z := Z) PE hq
    have PEp := replyPrevPlaceA (Z := Z) PE hq
    have := PE.rt q hq u hu
    rcases h with h | h
    · rw [h] at hin; omega
    · rw [h] at hin; omega
  · have hfoot : ScFootA Z.C m σ (wa u K) := by
      obtain ⟨y, k, hk, hx⟩ := H.scr.sc sc hc
      refine ⟨sc, hc, y, k, hk, ?_⟩
      have h32 := hx.hdr (K := 32#u64) (by simp) (by simp)
      have ee : scReplyA sc = scWA sc 32#u64 := by unfold scReplyA scWA layout.sc.REPLY; rfl
      rw [h, ee]
      exact hx.in_obj h32.2
    have hd := H.scp.th_out hfoot hty
    change (wa u K).val < u.val ∨ u.val + 4096 ≤ (wa u K).val at hd
    omega

theorem suspendOffTcbA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (hP : IPlacedA N Z.T E R Bf) {u K : U64} (hu : u ∈ Z.T)
    (hK : K = 3440#u64 ∨ K = 3472#u64 ∨ K = 3520#u64) :
    ¬ CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) (wa u K) :=
  suspendOffTcbNatA H hP hu (by rcases hK with rfl | rfl | rfl <;> simp)

/-- (item 9) The cancellation misses the TCBs' flags words. -/
theorem suspendOffFlagsA {s : S} {σ : State Unit} (H : SchedSRN st Z m κ s σ)
    (hP : IPlacedA N Z.T E R Bf) {u : U64} (hu : u ∈ Z.T) :
    ¬ CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) (wa u 3456#u64) :=
  suspendOffTcbNatA (K := 3456#u64) H hP hu (Or.inr (Or.inr (Or.inr (by decide))))

/-- What the cancellation prefix of `suspend` establishes. -/
def SuspendCancelPostA (st : machine.Store S) [L : LawfulStore st] (Z : XSetsA) (m : McState)
    (κ : U64 → U64) (N E R : Set U64) (Bf : Set (U64 × Word)) (s : S) (σ : State Unit) (t : U64) (s' : S) :
    Prop :=
  ∃ σ' stack', cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
    NtfnStateRel N Z.T (L.mem s') σ' ∧ IpcSchedRelA st Z m κ s' σ' ∧ EpStateRel Z.T E R Bf (L.mem s') σ' ∧
    ReplyStackRelA (L.mem s') R Z.C σ' (scNameA m) stack' ∧
    WritesIn st s s' (CancelReplyWA N Z.T Z.C E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION)) ∧
    CancelKeepA σ σ' ∧ ∃ y, σ'.kheap (specPtr t) = some (.tcb y) ∧ IpcFreeA y.tcbState

/-- **The cancellation in every thread state** (module docstring). -/
theorem suspendCancelA (hH : SchedHypsA st N Z.T (IpcSchedRelA st Z m κ))
    (hSched : CancelScheduleA st N Z.T (IpcSchedRelA st Z m κ))
    (hOE : SchedOpsEA st Z.T E R Bf (IpcSchedRelA st Z m κ)) (hP : IPlacedA N Z.T E R Bf)
    (P : IpcSchedPlacementA Z.th N E R Bf) (s : S) (a : A) (σ : State Unit) {stack : U64 → List U64}
    (H : IpcSchedRelA st Z m κ s σ) (RN : NtfnStateRel N Z.T (L.mem s) σ)
    (HE : EpStateRel Z.T E R Bf (L.mem s) σ) (HS : ReplyStackRelA (L.mem s) R Z.C σ (scNameA m) stack)
    {t : U64} (ht : t ∈ Z.T) {x : Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hReply : ∀ r', x.tcbState = .blockedOnReply r' → ∃ r ∈ R, specPtr r = r' ∧
      ∃ xr, σ.kheap r' = some (.reply xr) ∧ xr.replyTcb = some (specPtr t) ∧ ScReplyCovA Z.C m σ r')
    (hE : ∀ e', epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ (specPtr t)) (hC0 : ∀ c ∈ Z.C, c ≠ 0#u64) :
    ipc.cancel_ipc st ar s a t ⦃ r => r.2 = a ∧ SuspendCancelPostA st Z m κ N E R Bf s σ t r.1 ⦄ := by
  have hAct : Aligned (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) := by
    obtain ⟨Q, RR, H'⟩ := H
    exact nodeAt_aligned (H'.core.nodes _ H'.sch.cpuCs) (by simp [layout.node.SCHED_ACTION])
      (by simp [layout.node.SCHED_ACTION])
  by_cases hr : ∃ r', x.tcbState = .blockedOnReply r'
  · obtain ⟨r', hst⟩ := hr
    obtain ⟨r, hrR, he, xr, hkr, hback, cov⟩ := hReply r' hst
    subst he
    refine WP.spec_mono (cancel_ipc_replyA hSched hOE hP P s a σ H RN HE HS ht hrR hk hst hkr hback cov
      hC0 hAct) ?_
    rintro out ⟨h1, σ', stack', hc, hN', hS', hE', HS', -, hw, hk', y, hy, hin⟩
    exact ⟨h1, σ', stack', hc, hN', hS', hE', HS', hw, hk', y, hy, by rw [hin]; exact IpcFreeA.inactive⟩
  have hnr : ∀ r, x.tcbState ≠ .blockedOnReply r := fun r h => hr ⟨r, h⟩
  obtain ⟨σk, hk1, keep, skeep, y, hy, hfree⟩ := cancelIpc_keepA hk hnr
    (fun e' hb => (hE e' hb).2) (fun n' h => (hN n' h).2) hrep
  refine WP.spec_mono (WP.spec_and (cancel_ipc_rel hH hSched hOE hP s a σ RN HE H ht hk hnr hE hN hrep)
    (cancel_ipc_footA hP s a σ RN HE ht hk hnr hE hN hAct)) ?_
  rintro out ⟨⟨h1, σ', hc, hN', hE', hS'⟩, hw⟩
  have hσ : σ' = σk := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hc.symm.trans hk1)))
  subst hσ
  have hlink : ∀ d ∈ R, L.mem out.1 (rNextA d) = L.mem s (rNextA d) ∧
      L.mem out.1 (rPrevA d) = L.mem s (rPrevA d) := by
    intro d hd
    have off : ∀ b : U64, d.val + 8 ≤ b.val → b.val < d.val + 32 →
        ¬ CancelWA N Z.T E R Bf (L.nodeAt s (L.cpu s) layout.node.SCHED_ACTION) b := by
      intro b h1 h2 h
      have PE := hP.e
      rcases h with h | h | h
      · rcases h with ⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨u, hu, h | h⟩ | h
        · have := PE.er e he d hd; omega
        · have hrr := PE.rep r hr
          have hdd := PE.rep d hd
          omega
        · have := PE.rt d hd u hu
          obtain ⟨g1, g2⟩ := h
          unfold TWOffN at g2
          omega
        · have := PE.rt d hd u hu
          unfold TL at h
          omega
        · have := PE.br _ h d hd; omega
      · refine replyWordOffNFootA hP hd (b := b) (by omega) h2 ?_
        rcases h with ⟨n, hn, g1, g2⟩ | ⟨u, hu, h⟩
        · exact Or.inl ⟨n, hn, g1, g2⟩
        rcases h with h | h | h | h | h | h
        · exact Or.inr ⟨u, hu, Or.inl h⟩
        · exact Or.inr ⟨u, hu, Or.inr (Or.inl h)⟩
        · exact Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inl h))⟩
        · exact Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
        · exact Or.inr ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
        · exfalso
          have hta := PE.tcb u hu
          have hv : (wa u 3376#u64).val = u.val + 3376 := by rw [Notif.tfield_val hta] <;> simp
          have := PE.rt d hd u hu
          rw [h, hv] at h1 h2
          omega
      · obtain ⟨Q, RR, H'⟩ := H
        refine replyBlockOffMWrA H'.toSchedSRN P hd (b := b) (by omega) h2 ?_
        rw [h]
        exact swAction H'
    have n := replyNextPlaceA (Z := Z) hP.e hd
    have p := replyPrevPlaceA (Z := Z) hP.e hd
    exact ⟨hw.mem_eq n.1 (off _ (by omega) (by omega)), hw.mem_eq p.1 (off _ (by omega) (by omega))⟩
  have HS' : ReplyStackRelA (L.mem out.1) R Z.C σ' (scNameA m) stack :=
    HS.frame hlink (fun c _ y k hy => ⟨y, k, skeep.sc _ _ _ hy, rfl⟩)
      (fun d _ y hy => skeep.reply _ _ hy)
  exact ⟨h1, σ', stack, hc, hN', hS', hE', HS', hw.mono fun _ hb => Or.inl hb, keep, y, hy, hfree⟩

end
end
end Fl4ProofsA64.P3.Endp
