/-
P3 (aarch64, A64-P3-IPC gen 6, ruling (b)): **`cancel_ipc` on both IPC relations** (x86 `P3/IpcCancelAll`'s
`cancel_ipc_irelP`, without the `BlockedOnReply` arm; x86 merged the relations into `IpcRel`, here `NtfnStateRel` and
`EpStateRel` stay self-contained and are combined by one placement record).

* **`IPlacedA N T E R Bf`** (x86 `Ipc.IPlaced`): `NPlaced T N`, `EPlaced T E R Bf`, and notifications disjoint from
  endpoints, replies and the IPC-buffer words. A placement hypothesis, to be discharged from `PlaceA` / `HeapOK` at
  `JAtZA` (the typed heap's object disjointness), as `NPlaced` / `EPlaced`.
* Cross frames: `NKeep` (the words `NtfnStateRel` reads, but the links of TCBs blocked on no notification) and
  `NtfnStateRel.frameX`; `EKeep` (`EFoot` but the links of TCBs blocked on no endpoint) and `EpStateRel.frameX`; the
  endpoint code's writes miss `NKeep` (`nk_fault`, `nk_ep`, `nk_rep`), the notification dequeue misses `EKeep`
  (`ek_ntfn`). `notqE_of_code` / `notqN_of_code`: a TCB whose state word is not a queue code is in no queue.
* `set_thread_state_both`: `set_thread_state t Inactive` keeps both relations (the two `schedule_tcb` contracts of
  `SchedOpsA` and `SchedOpsEA`, conjoined: `WP.spec_and`), `SR` after the state word supplied by the caller's
  `stable`.
* The arms after `clear_fault` (`clear_both`): **`ntfn_arm`** (`cancel_signal`: notification dequeue, `Inactive`;
  `SchedHypsA.stable` with the gen-6 `NWrite` / `NtfnStep` / `NoBlockE`: the fault clear is branch 1 since a thread
  blocked on a notification is in `inClassR` whatever its fault, the state write branch 3), **`ep_armI`** (send /
  receive with or without a reply object: `EpCancelIpcA.cancel_arm` with `NtfnStateRel` carried, `final_inactiveI`,
  `reply_unlink_relI`, `reply_secondI`), the no-IPC arm (only the fault clear: `cancelIpc_plain`, branch 1).
* **`cancel_ipc_rel`**: for `t ∈ T` in any state but `BlockedOnReply`, from `SchedHypsA`, `SchedOpsA`, `SchedOpsEA`,
  `IPlacedA`, `RepOKA σ t` and the case / placement hypotheses `hE` (a thread blocked on an endpoint: its block word in
  `E`, queued there) and `hN` (on a notification: in `N`, queued there) (x86 `heE` / `hnN` / `hz`):
  `ipc.cancel_ipc st ar s a t ⦃ r => r.2 = a ∧ ∃ σ', cancelIpc (specPtr t) σ = ({((), σ')}, False) ∧
  NtfnStateRel N T (L.mem r.1) σ' ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄`.

**`cancelIpc_of_rel`** (x86 `IpcCancel.cancelIpc_top`) for a receiver with both IPC relations, the endpoint
holding it, and its reply backlink. **`Notif.send_signal_idle_bound_recv`** calls it before the wake-up.

No named premise.
-/
import Fl4ProofsA64.P3.EpCancelIpcA
import Fl4ProofsA64.P3.NtfnCancelAllA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P3.Notif

noncomputable section

/-! ## Placement and cross frames -/

/-- **The joint placement of the IPC objects** (x86 `IPlaced`). -/
structure IPlacedA (N T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) : Prop where
  n : NPlaced T N
  e : EPlaced T E R Bf
  ne : ∀ n ∈ N, ∀ e ∈ E, n.val + 64 ≤ e.val ∨ e.val + 16 ≤ n.val
  nr : ∀ n ∈ N, ∀ r ∈ R, n.val + 64 ≤ r.val ∨ r.val + 32 ≤ n.val
  nb : ∀ n ∈ N, ∀ a, BufW Bf a → a.val < n.val ∨ n.val + 64 ≤ a.val

section Cross
variable {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}

/-- The words `NtfnStateRel` reads, but the `Ep` links of TCBs blocked on no notification. -/
def NKeep (N T : Set U64) (m : U64 → U64) (b : U64) : Prop :=
  (∃ n ∈ N, n.val ≤ b.val ∧ b.val < n.val + 40) ∨
  (∃ y ∈ T, b = stA y ∨ b = tBlockA y ∨ b = badgeRegA y ∨ b = prioA y) ∨
  (∃ y ∈ T, m (tBlockA y) ∈ N ∧ (b = nextA .Ep y ∨ b = prevA .Ep y))

/-- `EFoot` but the `Ep` links of TCBs blocked on no endpoint. -/
def EKeep (T E R : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (m : U64 → U64) (b : U64) : Prop :=
  EFoot T E R Bf b ∧ ¬ ∃ y ∈ T, m (tBlockA y) ∉ E ∧ TL y b

theorem NKeep.vals (hP : NPlaced T N) {m : U64 → U64} {b : U64} (h : NKeep N T m b) :
    (∃ n ∈ N, n.val ≤ b.val ∧ b.val < n.val + 40) ∨
    (∃ y ∈ T, b.val = y.val + 3328 ∨ b.val = y.val + 3336 ∨ b.val = y.val + 256 ∨ b.val = y.val + 3448) ∨
    (∃ y ∈ T, m (tBlockA y) ∈ N ∧ (b.val = y.val + 3496 ∨ b.val = y.val + 3504)) := by
  rcases h with h | ⟨y, hy, h⟩ | ⟨y, hy, hm, h⟩
  · exact Or.inl h
  · have hya := hP.tcb y hy
    refine Or.inr (Or.inl ⟨y, hy, ?_⟩)
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (val_st hya)
    · exact Or.inr (Or.inl (val_blk hya))
    · refine Or.inr (Or.inr (Or.inl ?_)); rw [badgeRegA_eq, tfield_val hya (by simp)]; simp
    · exact Or.inr (Or.inr (Or.inr (val_prio hya)))
  · have hya := hP.tcb y hy
    refine Or.inr (Or.inr ⟨y, hy, hm, ?_⟩)
    rcases h with rfl | rfl
    · exact Or.inl (val_next hya)
    · exact Or.inr (val_prev hya)

theorem nw_not_efoot (hP : IPlacedA N T E R Bf) {n a : U64} (hn : n ∈ N) (h1 : n.val ≤ a.val)
    (h2 : a.val < n.val + 40) : ¬ EFoot T E R Bf a := by
  rintro (⟨e, he, h⟩ | ⟨r, hr, h⟩ | ⟨y, hy, hf | hl⟩ | hb)
  · have := hP.ne n hn e he; omega
  · have := hP.nr n hn r hr; omega
  · have := hf.range; have := hP.n.disj n hn y hy; omega
  · have := hP.n.disj n hn y hy; unfold TL at hl; omega
  · have := hP.nb n hn a hb; omega

theorem nk_fault (hP : IPlacedA N T E R Bf) {m : U64 → U64} {t b : U64} (ht : t ∈ T) (h : NKeep N T m b) :
    b.val ≠ (tFaultA t).val := by
  have hta := hP.e.tcb t ht
  rw [val_fault hta]
  rcases NKeep.vals hP.n h with ⟨n, hn, h1, h2⟩ | ⟨y, hy, h⟩ | ⟨y, hy, -, h⟩
  · have := hP.n.disj n hn t ht; omega
  · by_cases e : y = t
    · subst e; omega
    · have := tcb_disj hP.e ht hy e; omega
  · by_cases e : y = t
    · subst e; omega
    · have := tcb_disj hP.e ht hy e; omega

theorem nk_ep (hP : IPlacedA N T E R Bf) {m : U64 → U64} {e b : U64} (he : e ∈ E) {xs : List U64}
    (hxs : ∀ w ∈ xs, w ∈ T ∧ m (tBlockA w) = e) (h : NKeep N T m b) : ¬ EW e b ∧ ¬ ∃ w ∈ xs, TL w b := by
  rcases NKeep.vals hP.n h with ⟨n, hn, h1, h2⟩ | ⟨y, hy, h⟩ | ⟨y, hy, hm, h⟩
  · refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
    · have := hP.ne n hn e he; unfold EW at hw; omega
    · have := hP.n.disj n hn w (hxs w hw).1; unfold TL at hl; omega
  · refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
    · have := hP.e.et e he y hy; unfold EW at hw; omega
    · unfold TL at hl
      by_cases ew : w = y
      · subst ew; omega
      · have := tcb_disj hP.e hy (hxs w hw).1 ew; omega
  · refine ⟨fun hw => ?_, fun ⟨w, hw, hl⟩ => ?_⟩
    · have := hP.e.et e he y hy; unfold EW at hw; omega
    · unfold TL at hl
      by_cases ew : w = y
      · subst ew; rw [(hxs w hw).2] at hm; have := hP.ne e hm e he; omega
      · have := tcb_disj hP.e hy (hxs w hw).1 ew; omega

theorem nk_rep (hP : IPlacedA N T E R Bf) {m : U64 → U64} {r b : U64} (hr : r ∈ R) (h : NKeep N T m b) :
    b.val ≠ r.val := by
  rcases NKeep.vals hP.n h with ⟨n, hn, h1, h2⟩ | ⟨y, hy, h⟩ | ⟨y, hy, -, h⟩
  · have := hP.nr n hn r hr; omega
  · have := hP.e.rt r hr y hy; omega
  · have := hP.e.rt r hr y hy; omega

theorem ek_ntfn (hP : IPlacedA N T E R Bf) {m : U64 → U64} {n b : U64} (hn : n ∈ N) {xs : List U64}
    (hxs : ∀ w ∈ xs, w ∈ T ∧ m (tBlockA w) = n) (h : EKeep T E R Bf m b) :
    (∀ w ∈ xs, b ≠ nextA .Ep w ∧ b ≠ prevA .Ep w) ∧ b ≠ epHeadA n ∧ b ≠ epTSA n := by
  have hnE : n ∉ E := fun hnE => by have := hP.ne n hn n hnE; omega
  have ha := hP.n.ntfn n hn
  refine ⟨fun w hw => ⟨fun e => h.2 ⟨w, (hxs w hw).1, by rw [(hxs w hw).2]; exact hnE,
      Or.inl (by rw [e]; exact val_next (hP.e.tcb w (hxs w hw).1))⟩,
    fun e => h.2 ⟨w, (hxs w hw).1, by rw [(hxs w hw).2]; exact hnE,
      Or.inr (by rw [e]; exact val_prev (hP.e.tcb w (hxs w hw).1))⟩⟩, fun e => ?_, fun e => ?_⟩
  · have hv : b.val = n.val := by rw [e]; exact epHeadA_val
    exact nw_not_efoot hP hn (by omega) (by omega) h.1
  · have hv : b.val = n.val + 8 := by rw [e, epTSA_eq, nfield_val ha (by simp)]; simp
    exact nw_not_efoot hP hn (by omega) (by omega) h.1

section Rel
open Fl4SpecA64
variable {Z : Type}

/-- `NtfnStateRel` across memory agreeing on `NKeep` and a spec step keeping `Notif.KView`. -/
theorem _root_.Fl4ProofsA64.P3.Notif.NtfnStateRel.frameX {m m' : U64 → U64} {σ σ' : State Z} (hR : NtfnStateRel N T m σ) (hP : NPlaced T N)
    (hA : Agree m m' (NKeep N T m)) (hk : Notif.KView σ σ') : NtfnStateRel N T m' σ' := by
  have hst : ∀ y ∈ T, TFieldsEq m m' y := fun y hy =>
    ⟨hA _ (foot_st hP hy).1 (Or.inr (Or.inl ⟨y, hy, Or.inl rfl⟩)),
     hA _ (foot_blk hP hy).1 (Or.inr (Or.inl ⟨y, hy, Or.inr (Or.inl rfl)⟩)),
     hA _ (foot_breg hP hy).1 (Or.inr (Or.inl ⟨y, hy, Or.inr (Or.inr (Or.inl rfl))⟩)),
     hA _ (foot_prio hP hy).1 (Or.inr (Or.inl ⟨y, hy, Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  refine ⟨fun n hn => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hkx, hx⟩ := hR.ntfn n hn
    have ha := hP.ntfn n hn
    have g : ∀ K : U64, K.val < 40 → K.val % 8 = 0 →
        m' (core.num.U64.wrapping_add n K) = m (core.num.U64.wrapping_add n K) := fun K h1 h2 =>
      hA _ (nword hP hn h1 h2).1 (Or.inl ⟨n, hn, by rw [nfield_val ha (by omega)]; omega,
        by rw [nfield_val ha (by omega)]; omega⟩)
    have hw : NWordsEq m m' n :=
      ⟨by rw [Notif.epHeadA_eq]; exact g _ (by simp) (by simp), by rw [Notif.epTSA_eq]; exact g _ (by simp) (by simp),
       by rw [nBadgeA_eq]; exact g _ (by simp) (by simp), by rw [nBoundA_eq]; exact g _ (by simp) (by simp),
       by rw [nScA_eq]; exact g _ (by simp) (by simp)⟩
    refine ⟨x, hk.1 _ _ hkx, hx.frame hw fun y hy hq => ?_⟩
    obtain ⟨-, -, hb⟩ := hx.obj.blocked hq
    have hl : m (tBlockA y) ∈ N := by rw [hb]; exact hn
    exact ⟨(hst y hy).st, (hst y hy).blk, hA _ (foot_prev hP hy).1 (Or.inr (Or.inr ⟨y, hy, hl, Or.inr rfl⟩)),
      hA _ (foot_next hP hy).1 (Or.inr (Or.inr ⟨y, hy, hl, Or.inl rfl⟩))⟩
  · obtain ⟨x, hkx, hx⟩ := hR.tcb y hy
    obtain ⟨z, hkz, e1, e2, e3⟩ := hk.2 _ _ hkx
    have hx' := hx.frame (hst y hy)
    exact ⟨z, hkz, ⟨e1 ▸ hx'.st, fun n hn => hx'.blk n (e1 ▸ hn), e2 ▸ hx'.badge, e3 ▸ hx'.prio⟩⟩

/-- `EpStateRel` across memory agreeing on `EKeep` and a spec step keeping `Endp.KView`. -/
theorem EpStateRel.frameX {m m' : U64 → U64} {σ σ' : State Z} (hR : EpStateRel T E R Bf m σ)
    (hP : EPlaced T E R Bf) (hm : Agree m m' (EKeep T E R Bf m)) (hk : Endp.KView σ σ') :
    EpStateRel T E R Bf m' σ' := by
  have hTF : ∀ y ∈ T, ∀ a, Aligned a → TF y a → m' a = m a := fun y hy a ha hf =>
    hm a ha ⟨Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inl hf⟩)), fun ⟨w, hw, _, hl⟩ => by
      by_cases ew : w = y
      · subst ew; exact hl.not_tf hf
      · exact notTF_tcb hP hy hw ew (Or.inr hl) hf⟩
  refine ⟨fun e he => ?_, fun r hr => ?_, fun t ht => ?_, fun bp hb k hk' => ?_⟩
  · obtain ⟨x, hkx, hx⟩ := hR.ep e he
    have hnl : ∀ a, (a.val = e.val ∨ a.val = e.val + 8) → ¬ ∃ y ∈ T, m (tBlockA y) ∉ E ∧ TL y a := by
      rintro a ha ⟨y, hy, -, hl⟩; have := hP.et e he y hy; unfold TL at hl; omega
    refine ⟨x, hk.1 _ _ hkx, hx.frame (hm _ (a_head hP he).1 ⟨(a_head hP he).2, hnl _ (Or.inl (val_head e))⟩)
      (hm _ (a_ts hP he).1 ⟨(a_ts hP he).2, hnl _ (Or.inr (val_ts hP he))⟩) fun y hy hq => ?_⟩
    have hya := hP.tcb y hy
    have hb : m (tBlockA y) = e := (hx.blocked hq).2
    have hln : ∀ a, TL y a → EKeep T E R Bf m a := fun a hl =>
      ⟨Or.inr (Or.inr (Or.inl ⟨y, hy, Or.inr hl⟩)), fun ⟨w, hw, hwE, hl'⟩ => by
        by_cases ew : w = y
        · subst ew; exact hwE (hb ▸ he)
        · have := tcb_disj hP hy hw ew; unfold TL at hl hl'; omega⟩
    exact ⟨hTF y hy _ (a_st hya).1 (a_st hya).2, hTF y hy _ (a_blk hya).1 (a_blk hya).2,
      hm _ (a_prev hya).1 (hln _ (a_prev hya).2), hm _ (a_next hya).1 (hln _ (a_next hya).2)⟩
  · obtain ⟨x, hkx, hx⟩ := hR.reply r hr
    obtain ⟨y, hky, ey⟩ := hk.2.1 _ _ hkx
    refine ⟨y, hky, ?_⟩
    rw [ey, hx, hm _ (a_rtcb hP hr).1 ⟨(a_rtcb hP hr).2, ?_⟩]
    rintro ⟨w, hw, -, hl⟩; have := hP.rt r hr w hw; unfold TL at hl; rw [rTcbA_val] at hl; omega
  · obtain ⟨x, hkx, hx⟩ := hR.tcb t ht
    obtain ⟨y, hky, e1, e2, e3, e4, e5⟩ := hk.2.2.1 _ _ hkx
    have hx' := hx.frame (hP.tcb t ht) (fun a ha hf => hTF t ht a ha hf)
    exact ⟨y, hky, ⟨e1 ▸ hx'.st, fun e hb => hx'.blk e (e1 ▸ hb), fun e d hs => hx'.send e d (e1 ▸ hs),
      fun e r d hs => hx'.recv e r d (e1 ▸ hs), fun r hs => hx'.reply r (e1 ▸ hs), fun r => e2 ▸ hx'.regs r,
      e3 ▸ hx'.prio, e4 ▸ hx'.fault0, e4 ▸ hx'.faultT, e5 ▸ hx'.bound, e4 ▸ hx'.faultR⟩⟩
  · have hw : BufW Bf (bufW bp.1 k) := ⟨bp, hb, k, hk', rfl⟩
    rw [hm _ (a_buf hP hb hk').1 ⟨(a_buf hP hb hk').2, ?_⟩, hk.2.2.2]
    · exact hR.buf bp hb k hk'
    · rintro ⟨w, hw', -, hl⟩; have := hP.bt _ hw w hw'; unfold TL at hl; omega

end Rel

section Spec
open Fl4SpecA64

/-- A spec step replacing a non-notification object (a TCB only by one with the same state, badge and priority). -/
theorem nkview_upd {σ : State Unit} {p : ObjRef} {o o' : KernelObject} (hp : σ.kheap p = some o)
    (hn : ∀ z, o ≠ .notification z)
    (ht : ∀ x, o = .tcb x → ∃ y, o' = .tcb y ∧ y.tcbState = x.tcbState ∧ badgeOf y = badgeOf x ∧
      y.tcbPriority = x.tcbPriority) :
    Notif.KView σ (updK σ p o') := by
  refine ⟨fun q z hq => ?_, fun q x hq => ?_⟩
  · have : q ≠ p := fun e => by rw [e, hp] at hq; injection hq with hq; exact hn z hq
    rw [updK_kheap, Function.update_of_ne this, hq]
  · by_cases e : q = p
    · subst e
      rw [hp] at hq; injection hq with hq
      obtain ⟨y, rfl, h⟩ := ht x hq
      exact ⟨y, by rw [updK_kheap, Function.update_self], h⟩
    · exact ⟨x, by rw [updK_kheap, Function.update_of_ne e, hq], rfl, rfl, rfl⟩

/-- Replacing a notification keeps `Endp.KView`. -/
theorem ekview_updN {σ : State Unit} {p : ObjRef} {x : Notification} (hp : σ.kheap p = some (.notification x))
    (y : Notification) : Endp.KView σ (updK σ p (.notification y)) := by
  have hne : ∀ q o, σ.kheap q = some o → (∀ z, o ≠ .notification z) → q ≠ p := fun q o hq ho e => by
    rw [e, hp] at hq; injection hq with hq; exact ho x hq.symm
  refine ⟨fun q z hq => ?_, fun q z hq => ⟨z, ?_, rfl⟩, fun q z hq => ⟨z, ?_, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [updK_kheap, Function.update_of_ne (hne q _ hq fun _ h => by cases h), hq]
  · rw [updK_kheap, Function.update_of_ne (hne q _ hq fun _ h => by cases h), hq]
  · rw [updK_kheap, Function.update_of_ne (hne q _ hq fun _ h => by cases h), hq]

/-- `cancel_ipc` of a thread blocked on a notification: the fault clear, then `cancel_signal`. -/
theorem cancelIpc_ntfn {σ σ' : State Unit} {t n : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (hst : x.tcbState = .blockedOnNotification n)
    (h : cancelSignal (Z := Unit) t n (updK σ t (.tcb { x with tcbFault := none })) = ({((), σ')}, False)) :
    cancelIpc (Z := Unit) t σ = ({((), σ')}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  rw [hst] at h ⊢; exact h

theorem tsCode_five {ts : ThreadState} (h : tsCode ts = 5) : ∃ r, ts = .blockedOnReply r := by
  rcases ts with _ | _ | _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [tsCode] at h ⊢

/-- `cancel_ipc` of a thread in no IPC state: the fault clear only. -/
theorem cancelIpc_plain {σ : State Unit} {t : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    (h4 : ∀ e d, x.tcbState ≠ .blockedOnSend e d) (h3 : ∀ e r d, x.tcbState ≠ .blockedOnReceive e r d)
    (h6 : ∀ n, x.tcbState ≠ .blockedOnNotification n) (h5 : ∀ r, x.tcbState ≠ .blockedOnReply r) :
    cancelIpc (Z := Unit) t σ = ({((), updK σ t (.tcb { x with tcbFault := none }))}, False) := by
  unfold cancelIpc
  rw [nd_bind_one (getThreadState_eq hk), nd_bind_one (threadSet_eq _ hk)]
  rcases hs : x.tcbState with _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first
    | rfl
    | exact absurd hs (h4 _ _)
    | exact absurd hs (h3 _ _ _)
    | exact absurd hs (h6 _)
    | exact absurd hs (h5 _)

/-- (gen 7) **The outcome of `cancel_ipc` of a receiver** queued on its endpoint whose reply object (if any) points
back to it (`RepOKA`): single, the thread `Inactive` with its SC pointer, and the release queue, the time and every SC
object kept (what `RelIfBound` reads). -/
theorem cancelIpc_recv_out {σ : State Unit} {t e : ObjRef} {x : Tcb} (hk : σ.kheap t = some (.tcb x))
    {ro : Option ObjRef} {d : ReceiverPayload} (hst : x.tcbState = .blockedOnReceive e ro d)
    {z : Endpoint} (hkz : σ.kheap e = some (.endpoint z)) (hq : t ∈ z.epQueue) (hrep : RepOKA σ t) :
    ∃ σ' x', cancelIpc (Z := Unit) t σ = ({((), σ')}, False) ∧ σ'.kheap t = some (.tcb x') ∧
      x'.tcbState = .inactive ∧ x'.tcbSchedContext = x.tcbSchedContext ∧
      σ'.releaseQueue = σ.releaseQueue ∧ σ'.curTime = σ.curTime ∧
      (∀ q y n, σ'.kheap q = some (.schedContext y n) → σ.kheap q = some (.schedContext y n)) := by
  have het : e ≠ t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ t (.tcb { x with tcbFault := none })).kheap e = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne het, hkz]
  have hdq := tcbEpDequeue_eq (Z := Unit) hkz1 hq
  have hk2 : (updK (updK σ t (.tcb { x with tcbFault := none })) e (.endpoint (epDeq z t))).kheap t =
      some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_of_ne het.symm, updK_kheap, Function.update_self]
  cases ro with
  | none =>
    refine ⟨_, { { x with tcbFault := none } with tcbState := .inactive },
      cancelIpc_blocked hk none (Or.inr ⟨e, d, hst⟩) (bci_none (by rw [hst]; rfl) hdq hk2),
      by rw [stsAct_kheap, updK_kheap, Function.update_self], rfl, rfl, by rw [stsAct_releaseQueue]; rfl,
      by rw [stsAct_curTime]; rfl, fun q y n h => ?_⟩
    simp only [stsAct_kheap, updK_kheap, Function.update_apply] at h
    split_ifs at h <;> first | exact h | cases h
  | some r =>
    obtain ⟨xr, hkr, hback⟩ := hrep x hk e r d hst
    have hrt : r ≠ t := by intro h; rw [h, hk] at hkr; cases hkr
    have hre : r ≠ e := by intro h; rw [h, hkz] at hkr; cases hkr
    have hkr2 : (updK (updK σ t (.tcb { x with tcbFault := none })) e (.endpoint (epDeq z t))).kheap r =
        some (.reply xr) := by
      rw [updK_kheap, Function.update_of_ne hre, updK_kheap, Function.update_of_ne hrt, hkr]
    have hun := replyUnlinkTcb_eq hkr2 hback hk2 (x := { x with tcbFault := none }) hst
    refine ⟨_, { { { x with tcbFault := none } with tcbState := .inactive } with tcbState := .inactive },
      cancelIpc_blocked hk _ (Or.inr ⟨e, d, hst⟩)
      (bci_reply (x4 := { { x with tcbFault := none } with tcbState := .inactive }) (by rw [hst]; rfl) hdq hun
        (by rw [stsAct_kheap, updK_kheap, Function.update_self])),
      by rw [stsAct_kheap, updK_kheap, Function.update_self], rfl, rfl,
      by rw [stsAct_releaseQueue]; show (stsAct _ _).releaseQueue = _; rw [stsAct_releaseQueue]; rfl,
      by rw [stsAct_curTime]; show (stsAct _ _).curTime = _; rw [stsAct_curTime]; rfl,
      fun q y n h => ?_⟩
    simp only [stsAct_kheap, updK_kheap, Function.update_apply] at h
    split_ifs at h <;> first | exact h | cases h

end Spec

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

/-- A TCB whose state word is not 3 / 4 is in no endpoint queue. -/
theorem notqE_of_code {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : EpStateRel T E R Bf m σ) {t : U64}
    (h3 : (m (stA t)).val ≠ 3) (h4 : (m (stA t)).val ≠ 4) :
    ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue := by
  intro e he z hkz hq
  obtain ⟨xs, -, hxs, hB⟩ := (hR.at_ep he hkz).queue
  rw [hxs, List.mem_map] at hq
  obtain ⟨y, hy, ey⟩ := hq
  have := specPtr_inj ey
  subst this
  rcases (hB y hy).2 with h | h
  · exact h3 h
  · exact h4 h

/-- A TCB whose state word is not 6 is in no notification queue. -/
theorem notqN_of_code {m : U64 → U64} {σ : Fl4SpecA64.State Unit} (hR : NtfnStateRel N T m σ) {t : U64}
    (h6 : (m (stA t)).val ≠ 6) :
    ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → specPtr t ∉ z.ntfnObj.ntfnQueue := by
  intro n hn z hkz hq
  exact h6 ((hR.at_ntfn hn hkz).obj.blocked hq).2.1

theorem stA_ew (hP : EPlaced T E R Bf) {t : U64} (ht : t ∈ T) : EWrite T E R Bf (stA t) := by
  have hta := hP.tcb t ht
  refine Or.inr (Or.inr (Or.inl ⟨t, ht, Or.inl ⟨(a_st hta).2.1, ?_⟩⟩))
  rw [val_st hta]; unfold TWOffN; omega

/-- The cancellation steps use the notification frame for `schedule_tcb`. -/
abbrev CancelScheduleA (st : machine.Store S) [L : LawfulStore st] (N T : Set U64)
    (SR : S → Fl4SpecA64.State Unit → Prop) : Prop :=
  ∀ s σ (t : U64), NtfnStateRel N T (L.mem s) σ → SR s σ → t ∈ T →
    sched.schedule_tcb st s t ⦃ s' => Notif.FootEq N T (L.mem s) (L.mem s') ∧ SR s' (stsAct σ (specPtr t)) ⦄

/-- **`set_thread_state t Inactive`** of a TCB in no queue keeps both relations (`SR` after the state word from the
caller's `stable`). -/
theorem set_thread_state_both (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR)
    (hP : IPlacedA N T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hqN : ∀ n ∈ N, ∀ z, σ.kheap (specPtr n) = some (.notification z) → specPtr t ∉ z.ntfnObj.ntfnQueue)
    (hqE : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hSR1 : ∀ s1, WritesIn st s s1 (· = stA t) →
      SR s1 (updK σ (specPtr t) (.tcb { x with tcbState := .inactive }))) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ⦄ := by
  have hPN := hP.n
  have hPE := hP.e
  unfold sched.set_thread_state
  step with obj.Tcb.set_state.spec as ⟨s1, hs1⟩
  subst hs1
  obtain ⟨hRE1, -, -⟩ := write_state_rel hPE s σ hRE ht hk hqE .inactive (by decide) sched.TS_INACTIVE
    (by unfold sched.TS_INACTIVE; rfl)
  have hx := hRN.at_tcb ht hk
  obtain ⟨hw, hoth⟩ := twr_wr (st := st) hPN ht (K := 3328#u64) (Or.inl rfl) s sched.TS_INACTIVE
  rw [← stA_eq] at hw hoth
  have hRN1 : NtfnStateRel N T (L.mem (L.wr s (stA t) sched.TS_INACTIVE))
      (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) := by
    refine hRN.upd_tcb ht _ hw.ntfn hw.tcb hw.links (Or.inl hqN) ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wr_eq (foot_st hPN ht).1]; unfold sched.TS_INACTIVE; rfl
    · intro n hn; cases hn
    · show (L.mem _ (badgeRegA t)).bv = badgeOf x
      rw [badgeRegA_eq, hoth _ (by simp) (by simp) (by simp), ← badgeRegA_eq]; exact hx.badge
    · show (L.mem _ (prioA t)).val = x.tcbPriority.toNat
      rw [prioA_eq', hoth _ (by simp) (by simp) (by simp), ← prioA_eq']; exact hx.prio
  have hS1 := hSR1 _ (writesIn_wr (v := sched.TS_INACTIVE) (foot_st hPN ht).1)
  refine WP.spec_mono (WP.spec_and (hSched _ _ t hRN1 hS1 ht) (hOE.scheduleTcb _ _ t hRE1 hS1 ht)) ?_
  rintro s2 ⟨⟨hf, hS⟩, hfE, -⟩
  exact ⟨hRN1.frame hPN hf (Notif.KView.stsAct _ _), hRE1.frame hPE hfE (KView.stsAct' _ _), hS⟩

/-- `clear_fault`: both relations, the endpoint writes / step, the agreement. -/
theorem clear_both (hP : IPlacedA N T E R Bf) (s : S) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) :
    NtfnStateRel N T (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) ∧
    EpStateRel T E R Bf (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) ∧
    WritesIn st s (L.wr s (tFaultA t) 0#u64) (EWrite T E R Bf) ∧
    EpStep σ (updK σ (specPtr t) (.tcb { x with tcbFault := none })) ∧
    Agree (L.mem s) (L.mem (L.wr s (tFaultA t) 0#u64)) (fun b => b.val ≠ (tFaultA t).val) := by
  obtain ⟨hRE1, hW1, hS1, hag⟩ := clear_fault_rel hP.e s σ hRE ht hk
  exact ⟨hRN.frameX hP.n (hag.mono fun b hb => nk_fault hP ht hb)
    (nkview_upd hk (fun _ h => by cases h) fun _ h => by cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩), hRE1, hW1, hS1, hag⟩

/-! ## The notification arm -/

/-- `cancel_signal` after the fault clear (separate declaration at the post-dequeue state). -/
theorem cancel_signal_rel (hH : SchedHypsA st N T SR) (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR)
    (hP : IPlacedA N T E R Bf) (s1 : S) (σ1 : Fl4SpecA64.State Unit) (hRN1 : NtfnStateRel N T (L.mem s1) σ1)
    (hRE1 : EpStateRel T E R Bf (L.mem s1) σ1) (hS1 : SR s1 σ1) {t : U64} (ht : t ∈ T) {x1 : Fl4SpecA64.Tcb}
    (hk1 : σ1.kheap (specPtr t) = some (.tcb x1)) {n : U64} (hn : n ∈ N)
    (hst : x1.tcbState = .blockedOnNotification (specPtr n))
    {z : Fl4SpecA64.Notification} (hkz1 : σ1.kheap (specPtr n) = some (.notification z))
    (hq : specPtr t ∈ z.ntfnObj.ntfnQueue) :
    notification.cancel_signal st s1 t n ⦃ s' => ∃ σ', Fl4SpecA64.cancelSignal (Z := Unit) (specPtr t) (specPtr n) σ1 =
      ({((), σ')}, False) ∧ NtfnStateRel N T (L.mem s') σ' ∧ EpStateRel T E R Bf (L.mem s') σ' ∧ SR s' σ' ⦄ := by
  have hPN := hP.n
  have hPE := hP.e
  have hnt : specPtr n ≠ specPtr t := by intro h; rw [h, hk1] at hkz1; cases hkz1
  obtain ⟨xs, hw, hst1, hQ, hB⟩ : ∃ xs : List U64, z.ntfnObj = .waitingNtfn (xs.map specPtr) ∧
      stOf (L.mem s1) n = 1#u64 ∧ QueueRel (L.mem s1) T .Ep (qOf (L.mem s1) n) xs ∧
      ∀ y ∈ xs, BlockedOn (L.mem s1) n y := by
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
  have hmem : specPtr t ∈ Fl4SpecA64.ntfnQueueOf z := hq
  have hdq : Fl4SpecA64.tcbNtfnDequeue (Z := Unit) (specPtr t) (specPtr n) σ1 =
      ({((), updK σ1 (specPtr n) (.notification (afterDequeue z t)))}, False) := tcbNtfnDequeue_eq hkz1 hmem
  unfold notification.cancel_signal
  refine WP.spec_bind (ntfn_dequeue_full hPN s1 hn t xs hQ htx) ?_
  rintro s2 ⟨h1, h2, h3⟩
  obtain ⟨hRN2, hqN2⟩ := rel_after_dequeue hRN1 hn hkz1 hw hQ hB htx h1 h2 h3 hst1
  have hS2 : SR s2 (updK σ1 (specPtr n) (.notification (afterDequeue z t))) :=
    hH.stable _ _ _ _ hS1 h3.foot (NtfnStep.ntfnK (y := afterDequeue z t) hkz1 rfl rfl) (NoBlockE.ntfnK _ _ _)
  have hxsB : ∀ w ∈ xs, w ∈ T ∧ L.mem s1 (tBlockA w) = n := fun w hw => ⟨hQ.mem w hw, (hB w hw).2⟩
  have hRE2 : EpStateRel T E R Bf (L.mem s2) (updK σ1 (specPtr n) (.notification (afterDequeue z t))) :=
    hRE1.frameX hPE (fun b hb hk' => by
      obtain ⟨c1, c2, c3⟩ := ek_ntfn hP hn hxsB hk'
      exact h3.agree b hb c1 c2 c3) (ekview_updN hkz1 _)
  have hk2 : (updK σ1 (specPtr n) (.notification (afterDequeue z t))).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hnt.symm, hk1]
  have h6 : (L.mem s2 (stA t)).val = 6 := by
    rw [(hRE2.at_tcb ht hk2).st, hst]; rfl
  have hqE2 := notqE_of_code hRE2 (t := t) (by omega) (by omega)
  refine WP.spec_mono (set_thread_state_both hSched hOE hP s2 _ hRN2 hRE2 ht hk2 hqN2 hqE2 fun s3 hw => hH.stable _ _ _ _ hS2
      (hw.mono fun b hb => by subst hb; exact Or.inr ⟨t, ht, Or.inl rfl⟩) (NtfnStep.tcb hk2 .inactive x1.tcbArch)
      (NoBlockE.updT hk2 _ (Or.inr (Or.inr ⟨rfl, by rw [hst]; rfl, by rw [hst]; exact fun h => by cases h⟩)))) ?_
  rintro s3 ⟨hRN3, hRE3, hS3⟩
  refine ⟨_, ?_, hRN3, hRE3, hS3⟩
  unfold Fl4SpecA64.cancelSignal
  rw [nd_bind_one hdq]
  exact setThreadState_eq _ hk2

/-- **The notification arm of `cancel_ipc`** after the fault clear and the state read. -/
theorem ntfn_arm (hH : SchedHypsA st N T SR) (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR)
    (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hRN : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb}
    (hk : σ.kheap (specPtr t) = some (.tcb x)) {n : U64} (hn : n ∈ N)
    (hst : x.tcbState = .blockedOnNotification (specPtr n))
    {z : Fl4SpecA64.Notification} (hkz : σ.kheap (specPtr n) = some (.notification z))
    (hq : specPtr t ∈ z.ntfnObj.ntfnQueue) (hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = n) :
    (do
      let i ← obj.Tcb.block_obj st t (L.wr s (tFaultA t) 0#u64)
      let s2 ← notification.cancel_signal st (L.wr s (tFaultA t) 0#u64) t i
      ok (s2, a)) ⦃ r => r.2 = a ∧ ∃ σ', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hta := hP.e.tcb t ht
  obtain ⟨hRN1, hRE1, -, -, -⟩ := clear_both hP s σ hRN hRE ht hk
  have hS1 : SR (L.wr s (tFaultA t) 0#u64) (updK σ (specPtr t) (.tcb { x with tcbFault := none })) :=
    hH.stable _ _ _ _ hSR ((writesIn_wr (a_fault hta).1).mono fun b hb => by
        subst hb; exact Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)
      (NtfnStep.tcbF hk x.tcbState x.tcbArch none)
      (NoBlockE.updT hk _ (Or.inl ⟨rfl, fun _ => Or.inr (Or.inl ⟨_, hst⟩)⟩))
  have hnt : specPtr n ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr n) = some (.notification z) := by
    rw [updK_kheap, Function.update_of_ne hnt, hkz]
  step with obj.Tcb.block_obj.spec as ⟨i, hi⟩
  have hi' : i = n := hi.trans hb1
  subst hi'
  refine WP.spec_bind (cancel_signal_rel hH hSched hOE hP _ _ hRN1 hRE1 hS1 ht (x1 := { x with tcbFault := none })
    (by rw [updK_kheap, Function.update_self]) hn hst hkz1 hq) ?_
  rintro s2 ⟨σ', hcs, hRN2, hRE2, hS2⟩
  rw [WP.spec_ok]
  exact ⟨rfl, σ', cancelIpc_ntfn hk hst hcs, hRN2, hRE2, hS2⟩

/-! ## The endpoint arms, with `NtfnStateRel` -/

/-- `set_thread_state t Inactive` after endpoint writes from `(s0, σ0)` that changed no other TCB, of a thread blocked
on an endpoint at `σ0`: both relations, one `stable` step (`NoBlockE` branch 3). -/
theorem final_inactiveI (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    {s0 : S} {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) (s : S) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hR : EpStateRel T E R Bf (L.mem s) σ)
    (hW0 : WritesIn st s0 s (EWrite T E R Bf)) (hS0 : EpStep σ0 σ)
    {t : U64} (ht : t ∈ T) {x0 x : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk : σ.kheap (specPtr t) = some (.tcb x)) (hO0 : OnlyT σ0 σ (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq : ∀ e ∈ E, ∀ z, σ.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (h6 : tsCode x.tcbState ≠ 6) :
    sched.set_thread_state st s t sched.TS_INACTIVE ⦃ s' =>
      NtfnStateRel N T (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      EpStateRel T E R Bf (L.mem s') (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ∧
      SR s' (stsAct (updK σ (specPtr t) (.tcb { x with tcbState := .inactive })) (specPtr t)) ⦄ :=
  set_thread_state_both hSched hOE hP s σ hRN hR ht hk
    (notqN_of_code hRN (by rw [(hR.at_tcb ht hk).st]; exact h6)) hq fun s1 hw => hOE.stable _ _ _ _ hSR0
      (WritesIn.ew hW0 (hw.mono fun b hb => by subst hb; exact stA_ew hP.e ht))
      (hS0.trans (EpStep.tcb hk .inactive x.tcbArch))
      (NoBlockE.only hk0 (by rw [updK_kheap, Function.update_self]) (hO0.updP _) (Or.inr (Or.inr ⟨rfl, hblk⟩)))

/-- The receive arm's second `set_thread_state t Inactive`, from the state `reply_unlink` leaves. -/
theorem reply_secondI (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    (a : A) {s4 : S} {σ3 : Fl4SpecA64.State Unit} {t : U64} (ht : t ∈ T) {x3 : Fl4SpecA64.Tcb}
    (hk3 : σ3.kheap (specPtr t) = some (.tcb x3))
    (hq3 : ∀ e ∈ E, ∀ z, σ3.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (hRN4 : NtfnStateRel N T (L.mem s4) (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive }))
      (specPtr t)))
    (hR4 : EpStateRel T E R Bf (L.mem s4) (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive }))
      (specPtr t)))
    (hS4 : SR s4 (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t))) :
    (do
      let s5 ← sched.set_thread_state st s4 t sched.TS_INACTIVE
      ok (s5, a)) ⦃ r => r.2 = a ∧
      NtfnStateRel N T (L.mem r.1)
        (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t)) (specPtr t)
          (.tcb { { x3 with tcbState := .inactive } with tcbState := .inactive })) (specPtr t)) ∧
      EpStateRel T E R Bf (L.mem r.1)
        (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t)) (specPtr t)
          (.tcb { { x3 with tcbState := .inactive } with tcbState := .inactive })) (specPtr t)) ∧
      SR r.1 (stsAct (updK (stsAct (updK σ3 (specPtr t) (.tcb { x3 with tcbState := .inactive })) (specPtr t)) (specPtr t)
          (.tcb { { x3 with tcbState := .inactive } with tcbState := .inactive })) (specPtr t)) ⦄ := by
  obtain ⟨hk4, hq4, -, -⟩ := sts_facts hk3 hq3 .inactive
  refine WP.spec_bind (set_thread_state_both hSched hOE hP s4 _ hRN4 hR4 ht hk4
    (notqN_of_code hRN4 (by rw [(hRN4.at_tcb ht hk4).st]; show tsCode Fl4SpecA64.ThreadState.inactive ≠ 6; decide)) hq4 fun s1 hw => hOE.stable _ _ _ _ hS4
      (hw.mono fun b hb => by subst hb; exact stA_ew hP.e ht) (EpStep.tcb hk4 .inactive _)
      (NoBlockE.updT hk4 _ (Or.inl ⟨rfl, id⟩))) ?_
  rintro s5 ⟨hRN5, hR5, hS5⟩
  rw [WP.spec_ok]
  exact ⟨rfl, hRN5, hR5, hS5⟩

/-- `reply_unlink` of a receiver whose reply points back to it, after endpoint writes from `(s0, σ0)`: both
relations. -/
theorem reply_unlink_relI (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    {s0 : S} {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hRN2 : NtfnStateRel N T (L.mem s2) σ2) (hR2 : EpStateRel T E R Bf (L.mem s2) σ2)
    (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    (h6 : tsCode x1.tcbState ≠ 6)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr)) :
    ipc.reply_unlink st s2 i t ⦃ s3 =>
      NtfnStateRel N T (L.mem s3) (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      EpStateRel T E R Bf (L.mem s3) (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ∧
      SR s3 (stsAct (updK (updK σ2 (specPtr i) (.reply { xr with replyTcb := none }))
        (specPtr t) (.tcb { x1 with tcbState := .inactive })) (specPtr t)) ⦄ := by
  have hPE := hP.e
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hal := (a_rtcb hPE hiR).1
  have hag := agree_wr (L := L) (s := s2) (v := 0#u64) hal
  have hR3 : EpStateRel T E R Bf (L.mem (L.wr s2 (rTcbA i) 0#u64))
      (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
    hR2.upd_reply hPE hiR _ (hag.mono fun b hb => by rw [rTcbA_val]; exact hb.2) (by rw [rd_wr_eq hal, optRef_zero])
  have hRN3 : NtfnStateRel N T (L.mem (L.wr s2 (rTcbA i) 0#u64))
      (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })) :=
    hRN2.frameX hP.n (hag.mono fun b hb => by rw [rTcbA_val]; exact nk_rep hP hiR hb)
      (nkview_upd hkr2 (fun _ h => by cases h) fun _ h => by cases h)
  have hW3 : WritesIn st s2 (L.wr s2 (rTcbA i) 0#u64) (EWrite T E R Bf) :=
    (writesIn_wr hal).mono fun b hb => by subst hb; exact Or.inr (Or.inl ⟨i, hiR, rTcbA_val i⟩)
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  unfold ipc.reply_unlink
  step with obj.Reply.set_tcb.spec as ⟨s3, hs3⟩
  subst hs3
  exact final_inactiveI hSched hOE hP hSR0 _ _ hRN3 hR3 (WritesIn.ew hW02 hW3) (hS02.trans (EpStep.reply hkr2 none))
    ht hk0 hk3 (hO2.updO _ fun _ h => by cases h) hblk hq3 h6

/-- The receive arm with a reply object, after the dequeue: both relations. -/
theorem reply_armI (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    (a : A) {s0 : S} {σ0 : Fl4SpecA64.State Unit} (hSR0 : SR s0 σ0) {s2 : S} {σ2 : Fl4SpecA64.State Unit}
    (hRN2 : NtfnStateRel N T (L.mem s2) σ2) (hR2 : EpStateRel T E R Bf (L.mem s2) σ2)
    (hW02 : WritesIn st s0 s2 (EWrite T E R Bf)) (hS02 : EpStep σ0 σ2)
    {t : U64} (ht : t ∈ T) {x0 x1 : Fl4SpecA64.Tcb} (hk0 : σ0.kheap (specPtr t) = some (.tcb x0))
    (hk2 : σ2.kheap (specPtr t) = some (.tcb x1)) (hO2 : OnlyT σ0 σ2 (specPtr t))
    (hblk : Fl4SpecA64.runnable x0.tcbState = false ∧ x0.tcbState ≠ .idleThreadState)
    (hq2 : ∀ e ∈ E, ∀ z, σ2.kheap (specPtr e) = some (.endpoint z) → specPtr t ∉ z.epQueue)
    {i : U64} (hiR : i ∈ R) {xr : Fl4SpecA64.Reply} (hkr2 : σ2.kheap (specPtr i) = some (.reply xr))
    (hback : xr.replyTcb = some (specPtr t)) {ep : Fl4SpecA64.ObjRef} {d : Fl4SpecA64.ReceiverPayload}
    (hst1 : x1.tcbState = .blockedOnReceive ep (some (specPtr i)) d) :
    (do
      let s3 ← ipc.reply_unlink st s2 i t
      let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
      ok (s4, a)) ⦃ r => r.2 = a ∧ ∃ σ4 x4,
        Fl4SpecA64.replyUnlinkTcb (Z := Unit) (specPtr t) (specPtr i) σ2 = ({((), σ4)}, False) ∧
        σ4.kheap (specPtr t) = some (.tcb x4) ∧
        NtfnStateRel N T (L.mem r.1) (stsAct (updK σ4 (specPtr t) (.tcb { x4 with tcbState := .inactive })) (specPtr t)) ∧
        EpStateRel T E R Bf (L.mem r.1) (stsAct (updK σ4 (specPtr t) (.tcb { x4 with tcbState := .inactive })) (specPtr t)) ∧
        SR r.1 (stsAct (updK σ4 (specPtr t) (.tcb { x4 with tcbState := .inactive })) (specPtr t)) ⦄ := by
  have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk2] at hkr2; cases hkr2
  have hk3 : (updK σ2 (specPtr i) (.reply { xr with replyTcb := none })).kheap (specPtr t) = some (.tcb x1) := by
    rw [updK_kheap, Function.update_of_ne hit.symm, hk2]
  have hq3 := notq_updR (E := E) hq2 i { xr with replyTcb := none }
  refine WP.spec_bind (reply_unlink_relI hSched hOE hP hSR0 hRN2 hR2 hW02 hS02 ht hk0 hk2 hO2 hblk hq2
    (by rw [hst1]; simp [tsCode]) hiR hkr2) ?_
  rintro s4 ⟨hRN4, hR4, hS4⟩
  refine WP.spec_mono (reply_secondI hSched hOE hP a ht hk3 hq3 hRN4 hR4 hS4) ?_
  rintro r ⟨h1, h2, h3, h4⟩
  exact ⟨h1, _, _, replyUnlinkTcb_eq hkr2 hback hk2 hst1, by rw [stsAct_kheap, updK_kheap, Function.update_self],
    h2, h3, h4⟩

/-- `cancel_ipc`'s send / receive arm after the fault clear and the state read `w` (the extracted text). -/
def epArmProg {S A : Type} (st : machine.Store S) [L : LawfulStore st] (s : S) (a : A) (t w : U64) : Result (S × A) :=
  do
    let ep ← obj.Tcb.block_obj st t (L.wr s (tFaultA t) 0#u64)
    let s2 ← endpoint.ep_dequeue st (L.wr s (tFaultA t) 0#u64) ep t
    let s3 ←
      if w = sched.TS_BLOCKED_ON_RECV
      then
        do
        let i ← obj.Tcb.reply_obj st t s2
        if i != 0#u64
        then ipc.reply_unlink st s2 i t
        else ok s2
      else ok s2
    let s4 ← sched.set_thread_state st s3 t sched.TS_INACTIVE
    ok (s4, a)

/-- **The send / receive arm of `cancel_ipc`** after the fault clear and the state read `w`: both relations. -/
theorem ep_armI (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) (hSR : SR s σ) {t : U64} (ht : t ∈ T)
    {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x)) {e : U64} (he : e ∈ E)
    {z : Fl4SpecA64.Endpoint} (hkz : σ.kheap (specPtr e) = some (.endpoint z)) (hq : specPtr t ∈ z.epQueue)
    (hrep : RepOKA σ (specPtr t))
    (hRN1 : NtfnStateRel N T (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hR1 : EpStateRel T E R Bf (L.mem (L.wr s (tFaultA t) 0#u64)) (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hW1 : WritesIn st s (L.wr s (tFaultA t) 0#u64) (EWrite T E R Bf))
    (hS1 : EpStep σ (updK σ (specPtr t) (.tcb { x with tcbFault := none })))
    (hb1 : L.mem (L.wr s (tFaultA t) 0#u64) (tBlockA t) = e) {w : U64}
    (hcase : (∃ d, x.tcbState = .blockedOnSend (specPtr e) d ∧ w ≠ sched.TS_BLOCKED_ON_RECV) ∨
      (∃ ro d, x.tcbState = .blockedOnReceive (specPtr e) ro d ∧ w = sched.TS_BLOCKED_ON_RECV)) :
    epArmProg st s a t w ⦃ r => r.2 = a ∧ ∃ σ', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
        NtfnStateRel N T (L.mem r.1) σ' ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  unfold epArmProg
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hte : specPtr e ≠ specPtr t := by intro h; rw [h, hk] at hkz; cases hkz
  have hkz1 : (updK σ (specPtr t) (.tcb { x with tcbFault := none })).kheap (specPtr e) = some (.endpoint z) := by
    rw [updK_kheap, Function.update_of_ne hte, hkz]
  obtain ⟨xs, hQ, hxs, hB⟩ := (hR1.at_ep he hkz1).queue
  have htx : t ∈ xs := by
    have hq' := hq
    rw [hxs, List.mem_map] at hq'
    obtain ⟨y, hy, ey⟩ := hq'
    rw [← specPtr_inj ey]; exact hy
  have hblk : Fl4SpecA64.runnable x.tcbState = false ∧ x.tcbState ≠ .idleThreadState := by
    rcases hcase with ⟨d, hs, -⟩ | ⟨ro, d, hs, -⟩ <;> rw [hs] <;> exact ⟨rfl, fun h => by cases h⟩
  have h6 : tsCode x.tcbState ≠ 6 := by
    rcases hcase with ⟨d, hs, -⟩ | ⟨ro, d, hs, -⟩ <;> rw [hs] <;> simp [tsCode]
  step with obj.Tcb.block_obj.spec as ⟨ep, hep⟩
  have hep' : ep = e := hep.trans hb1
  subst hep'
  refine WP.spec_bind (WP.spec_and (ep_dequeue_raw hPE _ _ hR1 he hkz1 hq) (ep_dequeue_full hPE _ he t xs hQ htx)) ?_
  rintro s2 ⟨⟨hdq, hR2, hW2, hS2, hA2⟩, -, -, hQA, -⟩
  have hW02 := WritesIn.ew hW1 hW2
  have hS02 := hS1.trans hS2
  have hRN2 : NtfnStateRel N T (L.mem s2) (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))) :=
    hRN1.frameX hP.n (fun b hb hk' => hQA b hb (nk_ep hP he (fun w hw => ⟨hQ.mem w hw, (hB w hw).1⟩) hk'))
      (nkview_upd hkz1 (fun _ h => by cases h) fun _ h => by cases h)
  have hk2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr t) = some (.tcb { x with tcbFault := none }) := by
    rw [updK_kheap, Function.update_of_ne hte.symm, updK_kheap, Function.update_self]
  have hkz2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))).kheap (specPtr ep) = some (.endpoint (epDeq z (specPtr t))) := by
    rw [updK_kheap, Function.update_self]
  have hb2 : L.mem s2 (tBlockA t) = ep := (hA2 _ (a_blk hta).1 ⟨t, ht, (a_blk hta).2⟩).trans hb1
  have hq2 := dequeued_not_queued hR2 he hb2 hkz2 (epDeq_not_mem hxs hQ.nodup t)
  have hO2 : OnlyT σ (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
      (.endpoint (epDeq z (specPtr t)))) (specPtr t) :=
    ((OnlyT.refl σ _).updP _).updO _ fun _ h => by cases h
  rcases hcase with ⟨d, hs, hwr⟩ | ⟨ro, d, hs, hwr⟩
  · simp only [hwr, ↓reduceIte, bind_ok]
    refine WP.spec_bind (final_inactiveI hSched hOE hP hSR _ _ hRN2 hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2 h6) ?_
    rintro s4 ⟨hRN4, hR4, hS4⟩
    rw [WP.spec_ok]
    exact ⟨rfl, _, cancelIpc_blocked hk none (Or.inl ⟨_, d, hs, rfl⟩) (bci_none (by rw [hs]; rfl) hdq hk2),
      hRN4, hR4, hS4⟩
  · simp only [hwr, ↓reduceIte]
    have hrec := (hR2.at_tcb ht hk2).recv (specPtr ep) ro d hs
    step with obj.Tcb.reply_obj.spec as ⟨i, hi⟩
    have hi' : i = L.mem s2 (tReplyA t) := hi
    by_cases hi0 : i = 0#u64
    · have hro : ro = none := by rw [← hrec.1, ← hi', hi0, optRef_zero]
      subst hro
      simp only [hi0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine WP.spec_bind (final_inactiveI hSched hOE hP hSR _ _ hRN2 hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2 h6) ?_
      rintro s4 ⟨hRN4, hR4, hS4⟩
      rw [WP.spec_ok]
      exact ⟨rfl, _, cancelIpc_blocked hk none (Or.inr ⟨_, d, hs⟩) (bci_none (by rw [hs]; rfl) hdq hk2),
        hRN4, hR4, hS4⟩
    · have hro : ro = some (specPtr i) := by rw [← hrec.1, ← hi', optRef_ne hi0]
      subst hro
      have hiR : i ∈ R := by rw [hi']; exact hrec.2 (by simp)
      obtain ⟨xr, hkr, hback⟩ := hrep x hk _ _ d hs
      have hit : specPtr i ≠ specPtr t := by intro h; rw [h, hk] at hkr; cases hkr
      have hie : specPtr i ≠ specPtr ep := by intro h; rw [h, hkz] at hkr; cases hkr
      have hkr2 : (updK (updK σ (specPtr t) (.tcb { x with tcbFault := none })) (specPtr ep)
          (.endpoint (epDeq z (specPtr t)))).kheap (specPtr i) = some (.reply xr) := by
        rw [updK_kheap, Function.update_of_ne hie, updK_kheap, Function.update_of_ne hit, hkr]
      have hnz : (i != 0#u64) = true := by simpa using hi0
      simp only [hnz, ↓reduceIte]
      refine WP.spec_mono (reply_armI hSched hOE hP a hSR hRN2 hR2 hW02 hS02 ht hk hk2 hO2 hblk hq2 hiR hkr2 hback hs) ?_
      rintro r ⟨h1, σ4, x4, hun, hk4, hRN5, hR5, hS5⟩
      exact ⟨h1, _, cancelIpc_blocked hk _ (Or.inr ⟨_, d, hs⟩) (bci_reply (by rw [hs]; rfl) hdq hun hk4),
        hRN5, hR5, hS5⟩

/-! ## `cancel_ipc` -/

set_option maxHeartbeats 4000000 in
/-- **`cancel_ipc` refines l4v `cancel_ipc` on both IPC relations** (every state but `BlockedOnReply`), from `RepOKA`
and the case / placement hypotheses `hE` / `hN` (the endpoint or notification the thread is blocked on is tracked and
holds it in its queue). -/
theorem cancel_ipc_rel (hH : SchedHypsA st N T SR) (hSched : CancelScheduleA st N T SR) (hOE : SchedOpsEA st T E R Bf SR)
    (hP : IPlacedA N T E R Bf) (s : S) (a : A) (σ : Fl4SpecA64.State Unit)
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    {t : U64} (ht : t ∈ T) {x : Fl4SpecA64.Tcb} (hk : σ.kheap (specPtr t) = some (.tcb x))
    (hnr : ∀ r, x.tcbState ≠ .blockedOnReply r)
    (hE : ∀ e', Fl4SpecA64.epBlocked x.tcbState = some e' → L.mem s (tBlockA t) ∈ E ∧
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue)
    (hN : ∀ n', x.tcbState = .blockedOnNotification n' → L.mem s (tBlockA t) ∈ N ∧
      ∃ z, σ.kheap n' = some (.notification z) ∧ specPtr t ∈ z.ntfnObj.ntfnQueue)
    (hrep : RepOKA σ (specPtr t)) :
    ipc.cancel_ipc st ar s a t ⦃ r => r.2 = a ∧ ∃ σ', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      NtfnStateRel N T (L.mem r.1) σ' ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hPE := hP.e
  have hta := hPE.tcb t ht
  have hx := hRE.at_tcb ht hk
  have hxN := hRN.at_tcb ht hk
  obtain ⟨hRN1, hR1, hW1, hS1, hag⟩ := clear_both hP s σ hRN hRE ht hk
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
  have hN6S : sched.TS_BLOCKED_ON_NTFN ≠ sched.TS_BLOCKED_ON_SEND := by rw [tsVals.2.2.2.2, tsVals.2.2.2.1]; decide
  have hN6R : sched.TS_BLOCKED_ON_NTFN ≠ sched.TS_BLOCKED_ON_RECV := by rw [tsVals.2.2.2.2, tsVals.2.2.1]; decide
  -- the endpoint arms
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
    exact ep_armI hSched hOE hP s a σ hSR ht hk he hkz hq hrep hRN1 hR1 hW1 hS1 hbe
      (Or.inl ⟨d, hs, by rw [hwS]; exact hSR4.symm⟩)
  by_cases hRc : ∃ e' ro d, x.tcbState = .blockedOnReceive e' ro d
  · obtain ⟨e', ro, d, hs⟩ := hRc
    obtain ⟨e, he, rfl, hbe, z, hkz, hq⟩ := harm e' (by rw [hs]; rfl)
    have hwR := hcR _ ro d hs
    rw [if_neg (by rw [hwR]; exact hSR4), if_pos hwR]
    exact ep_armI hSched hOE hP s a σ hSR ht hk he hkz hq hrep hRN1 hR1 hW1 hS1 hbe (Or.inr ⟨ro, d, hs, hwR⟩)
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
    exact ntfn_arm hH hSched hOE hP s a σ hRN hRE hSR ht hk hnN hs hkz hq hb1
  have hw6 : w ≠ sched.TS_BLOCKED_ON_NTFN := fun h =>
    hNc (tsCode_six' (by rw [← hw', h, tsVals.2.2.2.2]; rfl))
  have hw5 : w ≠ sched.TS_BLOCKED_ON_REPLY := fun h => by
    obtain ⟨r, hr⟩ := tsCode_five (by rw [← hw', h]; unfold sched.TS_BLOCKED_ON_REPLY; rfl)
    exact hnr r hr
  rw [if_neg hw6, if_neg hw5, WP.spec_ok]
  refine ⟨rfl, _, cancelIpc_plain hk (fun e d h => hSd ⟨e, d, h⟩) (fun e r d h => hRc ⟨e, r, d, h⟩)
    (fun n h => hNc ⟨n, h⟩) hnr, hRN1, hR1, ?_⟩
  refine hOE.stable _ _ _ _ hSR hW1 hS1 (NoBlockE.updT hk _ (Or.inl ⟨rfl, fun hc => ?_⟩))
  rcases hc with h | h | ⟨e, d, h, -⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd ⟨e, d, h⟩ hSd
  · exact Or.inr (Or.inr (Or.inr h))

/-! ## Cancellation of a bound receiver -/

/-- A receive-blocked TCB in its endpoint queue can be cancelled while keeping both IPC relations and `SR`. -/
theorem cancelIpc_of_rel (hH : SchedHypsA st N T SR) (hSched : CancelScheduleA st N T SR)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf)
    (s : S) (a : A) (σ : Fl4SpecA64.State Unit) {t : U64} {x : Fl4SpecA64.Tcb}
    (hRN : NtfnStateRel N T (L.mem s) σ) (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ)
    (ht : t ∈ T) (hk : σ.kheap (specPtr t) = some (.tcb x)) (hrb : Fl4SpecA64.receiveBlocked x.tcbState = true)
    (hrep : RepOKA σ (specPtr t)) (heE : L.mem s (tBlockA t) ∈ E)
    (hz : ∀ e', Fl4SpecA64.epBlocked x.tcbState = some e' →
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ specPtr t ∈ z.epQueue) :
    ipc.cancel_ipc st ar s a t ⦃ r => ∃ σ' x', Fl4SpecA64.cancelIpc (Z := Unit) (specPtr t) σ = ({((), σ')}, False) ∧
      NtfnStateRel N T (L.mem r.1) σ' ∧ EpStateRel T E R Bf (L.mem r.1) σ' ∧ SR r.1 σ' ∧
      σ'.kheap (specPtr t) = some (.tcb x') ∧ x'.tcbState = .inactive ∧ RelIfBound σ' (specPtr t) ⦄ := by
  obtain ⟨e, ro, d, hst⟩ : ∃ e ro d, x.tcbState = .blockedOnReceive e ro d := by
    generalize x.tcbState = ts at hrb ⊢
    cases ts <;> first | exact ⟨_, _, _, rfl⟩ | simp [Fl4SpecA64.receiveBlocked] at hrb
  obtain ⟨z, hkz, hq⟩ := hz e (by rw [hst]; rfl)
  obtain ⟨σ', x', hc, hk', hin, hsc, hrq, hct, hscs⟩ := cancelIpc_recv_out hk hst hkz hq hrep
  have hrel : RelIfBound σ (specPtr t) := hOE.rd _ _ _ _ hSR hk (Or.inr (Or.inr (Or.inr ⟨_, _, _, hst⟩)))
  refine WP.spec_mono (cancel_ipc_rel hH hSched hOE hP s a σ hRN hRE hSR ht hk (fun r h => by rw [hst] at h; cases h)
    (fun e' hb => ⟨heE, hz e' hb⟩) (fun n' h => by rw [hst] at h; cases h) hrep) ?_
  rintro r ⟨-, σ'', hc'', hRN', hRE', hS'⟩
  rw [hc] at hc''
  have he : σ' = σ'' := congrArg Prod.snd (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst hc''))
  subst he
  refine ⟨_, x', hc, hRN', hRE', hS', hk', hin, RelIfBound.keep hrel hrq hct (fun y hy => ?_) hscs⟩
  rw [hk'] at hy
  injection hy with hy; injection hy with hy
  subst hy
  exact ⟨x, hk, hsc.symm⟩

end Cross

end

end Fl4ProofsA64.P3.Endp

namespace Fl4ProofsA64.P3.Notif
open fl4_core_a64 Fl4ProofsA64.P1 Endp

noncomputable section

variable {S A : Type} {st : machine.Store S} {ar : machine.Arch A} [L : LawfulStore st]
  {N T E R : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
  {SR : S → Fl4SpecA64.State Unit → Prop} {DL : S → U64 → Prop}

/-- **Idle, bound TCB blocked on a receive**: its IPC is cancelled, then it
is woken with the badge. -/
theorem send_signal_idle_bound_recv (hH : SchedHypsA st N T SR) (hO : SchedOpsA st ar N T SR DL)
    (hOE : SchedOpsEA st T E R Bf SR) (hP : IPlacedA N T E R Bf) (s : S) (a : A)
    (σ : Fl4SpecA64.State Unit) (hR : NtfnStateRel N T (L.mem s) σ)
    (hRE : EpStateRel T E R Bf (L.mem s) σ) (hSR : SR s σ) {n : U64} (hn : n ∈ N)
    {x : Fl4SpecA64.Notification} (hk : σ.kheap (specPtr n) = some (.notification x)) (hidle : x.ntfnObj = .idleNtfn)
    {t : Fl4SpecA64.ObjRef} {tcb : Fl4SpecA64.Tcb} (hb : x.ntfnBoundTcb = some t) (hkt : σ.kheap t = some (.tcb tcb))
    (hrb : Fl4SpecA64.receiveBlocked tcb.tcbState = true)
    (hrep : RepOKA σ t) (heE : L.mem s (tBlockA (L.mem s (nBoundA n))) ∈ E)
    (hz : ∀ e', Fl4SpecA64.epBlocked tcb.tcbState = some e' →
      ∃ z, σ.kheap e' = some (.endpoint z) ∧ t ∈ z.epQueue) (badge : U64)
    (hon : L.mem s (affA (L.mem s (nBoundA n))) = L.cpu s) (hdl : DL s n) :
    notification.send_signal st ar s a n badge ⦃ r => ¬ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).2 ∧
      ∃ σ', ((), σ') ∈ (Fl4SpecA64.sendSignal (specPtr n) badge.bv σ).1 ∧ NtfnStateRel N T (L.mem r.1) σ' ∧ SR r.1 σ' ⦄ := by
  have hx := hR.at_ntfn hn hk
  obtain ⟨hb0, hbt⟩ := optRef_some (hx.bound ▸ hb)
  subst hbt
  have hiT := hx.bound_mem hb0
  have hy := hR.at_tcb hiT hkt
  have hs3 : L.mem s (stA (L.mem s (nBoundA n))) = sched.TS_BLOCKED_ON_RECV := by
    have h3 := hy.st
    rw [tsVals.2.2.1]
    apply UScalar.eq_of_val_eq
    revert hrb h3
    cases tcb.tcbState with
    | ext e => cases e <;> simp [tsCode, Fl4SpecA64.receiveBlocked]
    | _ => simp [tsCode, Fl4SpecA64.receiveBlocked]
  unfold notification.send_signal
  step with obj.Ntfn.state.spec as ⟨ns, hns⟩
  have hIdle : ns = obj.NTFN_IDLE := by rw [hns]; exact stOf_idle hx.obj hidle
  simp only [hIdle, ↓reduceIte]
  step with obj.Ntfn.bound_tcb.spec as ⟨i, hi⟩
  step with obj.Tcb.is_null.spec as ⟨b, hNull⟩
  subst i
  simp only [hNull, hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
  step with obj.Tcb.state.spec as ⟨ts, hts⟩
  simp only [hts, hs3, ↓reduceIte]
  refine WP.spec_bind (cancelIpc_of_rel hH hO.scheduleTcb hOE hP s a σ hR hRE hSR hiT hkt hrb hrep heE hz) ?_
  rintro ⟨s1, a1⟩ ⟨σ1, x1, hc, hR1, -, hSR1, hk1, hin, hrb1⟩
  have hspec : Fl4SpecA64.sendSignal (specPtr n) badge.bv σ = specWake (specPtr (L.mem s (nBoundA n))) (specPtr n) badge.bv σ1 := by
    unfold Fl4SpecA64.sendSignal
    rw [nd_bind_one (getNotification_eq hk)]
    simp only [hidle, hb]
    rw [nd_bind_one (getThreadState_eq hkt)]
    simp only [hrb, ↓reduceIte]
    rw [nd_bind_one hc]
    rfl
  rw [hspec]
  have hq1 : ∀ n' ∈ N, ∀ z, σ1.kheap (specPtr n') = some (.notification z) →
      specPtr (L.mem s (nBoundA n)) ∉ z.ntfnObj.ntfnQueue := by
    intro n' hn' z hz hm
    obtain ⟨-, h6, -⟩ := (hR1.at_ntfn hn' hz).obj.blocked hm
    have := (hR1.at_tcb hiT hk1).st
    rw [hin, h6] at this
    cases this
  exact wake_refines hH hO hP.n s1 a1 σ1 hR1 hSR1 hiT hn hk1 hq1 badge (Or.inr hrb1) (by rw [hin]; rfl)
    (by rw [hin]; exact fun h => by cases h) ((hO.coreKeep _ _ _ _ hSR hSR1).onCore hiT hon) hR hSR hdl
    (cancelIpc_recv_nscK hkt hrb hc)

end
end Fl4ProofsA64.P3.Notif
